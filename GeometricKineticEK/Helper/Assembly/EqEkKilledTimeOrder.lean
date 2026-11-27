/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitZeroOnTarget
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitFixedTimeStrongConvergence
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitLocallyUniformKilledLimit
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution

/-! # Time order for the selected killed evolution -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian Distributions

namespace GKEK.Internal.Assembly

private instance instAssemblyKilledTimeOrderGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem killedTimeOrder_volumeRestrict_le_smulGibbs {d : ℕ}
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

private theorem killedTimeOrder_densityContinuous {d : ℕ}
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



private theorem killedTimeOrder_spacetimeVolumeRestrict_le_smulGibbs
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
      (killedTimeOrder_densityContinuous U ε hUlip).continuousOn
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
    have hPdom := killedTimeOrder_volumeRestrict_le_smulGibbs U ε a P ha hP hρ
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

private theorem killedTimeOrder_gradientMemLp {d : ℕ}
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

private theorem killedTimeOrder_gradPCoord {d : ℕ}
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

private theorem killedTimeOrder_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (killedTimeOrder_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem killedTimeOrder_gradPZeroOff {d : ℕ}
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

private theorem killedTimeOrder_tsupportOfZeroOff {α β : Type*}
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

private theorem killedTimeOrder_phaseMkSelf {d : ℕ}
    (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem killedTimeOrder_differentialCongr {d : ℕ}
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
      simpa [killedTimeOrder_phaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [killedTimeOrder_phaseMkSelf] using hc.tendsto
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

private theorem killedTimeOrder_gradPSmooth {d : ℕ}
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
    exact killedTimeOrder_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i



set_option linter.style.haveILetI false in
private theorem killedTimeOrder_locallyIntegrableOfLocallyMemLp {d : ℕ}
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
private theorem killedTimeOrder_penalizedSolutionToCauchy {d : ℕ}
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
      have hGmem := killedTimeOrder_gradientMemLp U ε T Gsp hT hGmeas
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
        obtain ⟨a, ha, hdom⟩ := killedTimeOrder_spacetimeVolumeRestrict_le_smulGibbs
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
          (killedTimeOrder_gradPSmooth φ hφ.1).continuous
        have hGradSupport : tsupport (GKEK.gradP φ) ⊆ K :=
          killedTimeOrder_tsupportOfZeroOff
            (fun z hz => killedTimeOrder_gradPZeroOff φ z hz)
        have hGradZero : ∀ z ∉ D, GKEK.gradP φ z = 0 := by
          intro z hz
          exact image_eq_zero_of_notMem_tsupport
            (fun hz' => hz (hφD (hGradSupport hz')))
        have hφZero : ∀ z ∉ D, φ z = 0 := by
          intro z hz
          exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφD hz'))
        have huLoc := killedTimeOrder_locallyIntegrableOfLocallyMemLp
          D hDopen (Function.uncurry w) hWlocal
        have hGLoc := killedTimeOrder_locallyIntegrableOfLocallyMemLp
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
                (killedTimeOrder_gradPComponent φ z i)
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
        rcases killedTimeOrder_differentialCongr ψm ψ z hlocal with
          ⟨hdt, hq, hp, hlap⟩
        have hadj : GKEK.adjOp U γ ε ψm z = GKEK.adjOp U γ ε ψ z := by
          unfold GKEK.adjOp
          rw [hq, hp, hlap]
        have hval : ψm z = ψ z := hlocal.self_of_nhds
        simp [Am, A, hdt, hadj, hval]
      have hAzero (z : ℝ × GKEK.Phase d) (hz : T ≤ z.1) : Am z = 0 := by
        have hlocal := hlocalAbove z hz
        rcases killedTimeOrder_differentialCongr ψm (fun _ => 0) z hlocal with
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

private theorem killedTimeOrder_positiveDimension {d : ℕ}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (hU : GKEK.Standing U qa qb) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hU.ne (Subsingleton.elim _ _)

private theorem killedTimeOrder_confinement {d : ℕ}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (hU : GKEK.Standing U qa qb) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

private theorem killedTimeOrder_terminalClosed {d : ℕ}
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

private theorem killedTimeOrder_terminalMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : MeasurableSet B :=
  (killedTimeOrder_terminalClosed U lam qb B hB).measurableSet

private theorem killedTimeOrder_gibbsAE_to_volumeAE {d : ℕ}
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

private theorem killedTimeOrder_continuousOn_nonneg_of_gibbsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (S : Set (GKEK.Phase d)) (hS : IsOpen S) (f : GKEK.Phase d → ℝ)
    (hf : ContinuousOn f S) (hAE : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x) :
    ∀ x ∈ S, 0 ≤ f x := by
  have hAEvol := killedTimeOrder_gibbsAE_to_volumeAE U ε hUlip hAE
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

private theorem killedTimeOrder_eLpNormTendstoOfIntegralSq
    {ι α : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (f : ι → α → ℝ)
    (hmem : ∀ i, MemLp (f i) (2 : ℝ≥0∞) μ)
    (hsq : Tendsto (fun i => ∫ x, (f i x) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (2 : ℝ≥0∞) μ) l (𝓝 0) := by
  have hformula (i : ι) : eLpNorm (f i) (2 : ℝ≥0∞) μ =
      ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (hmem i)]
    congr 1
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hnorm : ∀ x, ‖f i x‖ ^ (2 : ℝ) = (f i x) ^ 2 := by
      intro x
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    rw [Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hsqrt : Tendsto (fun i => Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hofReal : Tendsto
      (fun i => ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ))) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt)
  have hfun : (fun i => eLpNorm (f i) (2 : ℝ≥0∞) μ) =
      fun i => ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) :=
    funext hformula
  rw [hfun]
  exact hofReal

private theorem killedTimeOrder_rateOrder {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    {k₁ k₂ : {k : ℝ // 0 < k}} (hk : k₁.1 ≤ k₂.1)
    (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) :
    0 ≤ w ε k₁.1 t x ∧ w ε k₂.1 t x ≤ w ε k₁.1 t x := by
  classical
  let hconf := killedTimeOrder_confinement hU
  have hdim := killedTimeOrder_positiveDimension hU
  have hBmeas := killedTimeOrder_terminalMeasurable U lam qb B hB
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κHi : GKEK.Phase d → ℝ := fun y => k₂.1 * B.indicator (fun _ => 1) y
  let κLo : GKEK.Phase d → ℝ := fun y => k₁.1 * B.indicator (fun _ => 1) y
  have hCauchy (k : {k : ℝ // 0 < k}) :
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg
        hconf γ hγ ε hε f g
        (fun y => k.1 * B.indicator (fun _ => 1) y)
        (fun s y => w ε k.1 s y) := by
    exact killedTimeOrder_penalizedSolutionToCauchy U B γ ε k.1
      (fun s y => w ε k.1 s y) hU.lip hU.nonneg hconf hγ hε k.2 hBmeas
      (hw k.1 k.2)
  have hf_nonneg : ∀ y, 0 ≤ f y := by
    intro y
    by_cases hy : y ∈ B <;> simp [f, hy]
  have hg_nonneg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z := by
    filter_upwards [] with z
    simp [g]
  have hκ_order : ∀ᵐ y ∂GKEK.gibbs U ε, κLo y ≤ κHi y := by
    filter_upwards [] with y
    by_cases hy : y ∈ B <;> simp [κLo, κHi, hy, hk]
  have hcmp := GKEK.Internal.Wells.cauchy_ordered_absorption hdim .forward U
    hU.lip hU.nonneg hconf γ ε hγ hε f g κHi κLo
    (fun s y => w ε k₂.1 s y) (fun s y => w ε k₁.1 s y)
    (ae_of_all _ hf_nonneg) hg_nonneg hκ_order (hCauchy k₂) (hCauchy k₁)
  have hnonnegAE : ∀ᵐ y ∂GKEK.gibbs U ε, 0 ≤ w ε k₁.1 t y :=
    hcmp.2.2.1 t ht.le
  have horderAE : ∀ᵐ y ∂GKEK.gibbs U ε,
      w ε k₂.1 t y ≤ w ε k₁.1 t y := hcmp.2.2.2 t ht.le
  have hsliceCont (k : {k : ℝ // 0 < k}) :
      Continuous (fun y : GKEK.Phase d => w ε k.1 t y) := by
    have hsol := hw k.1 k.2
    have hmap : MapsTo (fun y : GKEK.Phase d => (t, y)) Set.univ
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro y _
      exact ⟨ht, Set.mem_univ _⟩
    have hcontOn := hsol.cont.comp
      (continuous_const.prodMk continuous_id).continuousOn hmap
    change ContinuousOn (fun y : GKEK.Phase d => w ε k.1 t y) Set.univ at hcontOn
    exact continuousOn_univ.mp hcontOn
  have hnonneg := killedTimeOrder_continuousOn_nonneg_of_gibbsAE U ε hU.lip
    Set.univ isOpen_univ (fun y => w ε k₁.1 t y) (hsliceCont k₁).continuousOn hnonnegAE
  have hdiffAE : ∀ᵐ y ∂GKEK.gibbs U ε,
      0 ≤ w ε k₁.1 t y - w ε k₂.1 t y := by
    filter_upwards [horderAE] with y hy
    exact sub_nonneg.mpr hy
  have hdiffCont : Continuous (fun y : GKEK.Phase d =>
      w ε k₁.1 t y - w ε k₂.1 t y) := (hsliceCont k₁).sub (hsliceCont k₂)
  have hdiff := killedTimeOrder_continuousOn_nonneg_of_gibbsAE U ε hU.lip
    Set.univ isOpen_univ (fun y => w ε k₁.1 t y - w ε k₂.1 t y)
    hdiffCont.continuousOn hdiffAE
  exact ⟨hnonneg x (Set.mem_univ _), sub_nonneg.mp (hdiff x (Set.mem_univ _))⟩

set_option linter.style.haveILetI false in
private theorem killedTimeOrder_sliceMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (hconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d))
    (k : ℝ) (w : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.IsPenalizedSolution U γ ε B k w)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (w t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hUlip hconf
  letI instAssemblyKilledTimeOrderSliceGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
  obtain ⟨C, hC⟩ := hSol.bdd
  have hmeas : Measurable (fun x : GKEK.Phase d => w t x) :=
    hSol.meas.comp (measurable_const.prodMk measurable_id)
  apply MemLp.of_bound hmeas.aestronglyMeasurable (max C 0)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  exact (hC t ht x).trans (le_max_left _ _)

private theorem killedTimeOrder_maxZero_le (a b : ℝ) :
    max a 0 ≤ max b 0 + |a - b| := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have hb : b ≤ max b 0 := le_max_left _ _
    have hdiff : a - b ≤ |a - b| := le_abs_self _
    linarith
  · rw [max_eq_right (le_of_not_ge ha)]
    positivity

private theorem killedTimeOrder_eLpNormAbs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (p : ℝ≥0∞) : eLpNorm (fun x => |f x|) p μ = eLpNorm f p μ := by
  simpa [Real.norm_eq_abs] using eLpNorm_norm f hf

private theorem killedTimeOrder_limitAEOrder {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (fun x => GKEK.Internal.Assembly.selectedKilledEvolution w ε (t + s) x) ≤ᵐ[
      GKEK.gibbs U ε]
      (fun x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) := by
  classical
  let μ := GKEK.gibbs U ε
  let hconf := killedTimeOrder_confinement hU
  have hdim := killedTimeOrder_positiveDimension hU
  have hBmeas := killedTimeOrder_terminalMeasurable U lam qb B hB
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ (k : {k : ℝ // 0 < k}) : GKEK.Phase d → ℝ :=
    fun x => k.1 * B.indicator (fun _ => 1) x
  have hCauchy (k : {k : ℝ // 0 < k}) :
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg
        hconf γ hγ ε hε f g (κ k) (fun r x => w ε k.1 r x) := by
    exact killedTimeOrder_penalizedSolutionToCauchy U B γ ε k.1
      (fun r x => w ε k.1 r x) hU.lip hU.nonneg hconf hγ hε k.2 hBmeas
      (hw k.1 k.2)
  have hzero := GKEK.Internal.Assembly.penaltyLimitZeroOnTarget
    U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  obtain ⟨vₛ, hvₛMem, hvₛEq, hvₛSq, hvₛ01⟩ :=
    GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw s hs
  obtain ⟨vₜ, hvₜMem, hvₜEq, hvₜSq, hvₜ01⟩ :=
    GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht
  obtain ⟨vPlus, hvPlusMem, hvPlusEq, hvPlusSq, hvPlus01⟩ :=
    GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw (t + s) (by linarith)
  have hvₛle : ∀ᵐ x ∂μ, vₛ x ≤ f x := by
    have hzeroB := hzero.2.1 s hs
    filter_upwards [hvₛEq, hvₛ01, hzeroB] with x hxEq hx01 hxZero
    by_cases hxB : x ∈ B
    · have hxv : vₛ x = 0 := hxEq.trans (hxZero hxB)
      simpa [f, hxB] using le_of_eq hxv
    · simpa [f, hxB] using hx01.2
  have herrₛ : Tendsto
      (fun k : {k : ℝ // 0 < k} =>
        eLpNorm (fun x => w ε k.1 s x - vₛ x) (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    have h := killedTimeOrder_eLpNormTendstoOfIntegralSq
      (fun k x => w ε k.1 s x - vₛ x)
      (fun k : {k : ℝ // 0 < k} => (killedTimeOrder_sliceMemLp U γ ε hε hU.lip hconf B k.1
        (fun r x => w ε k.1 r x) (hw k.1 k.2) (le_of_lt hs)).sub hvₛMem)
      (by simpa [μ] using hvₛSq)
    simpa [μ] using h
  have herrₜ : Tendsto
      (fun k : {k : ℝ // 0 < k} =>
        eLpNorm (fun x => w ε k.1 t x - vₜ x) (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    have h := killedTimeOrder_eLpNormTendstoOfIntegralSq
      (fun k x => w ε k.1 t x - vₜ x)
      (fun k : {k : ℝ // 0 < k} => (killedTimeOrder_sliceMemLp U γ ε hε hU.lip hconf B k.1
        (fun r x => w ε k.1 r x) (hw k.1 k.2) (le_of_lt ht)).sub hvₜMem)
      (by simpa [μ] using hvₜSq)
    simpa [μ] using h
  have herrPlus : Tendsto
      (fun k : {k : ℝ // 0 < k} =>
        eLpNorm (fun x => w ε k.1 (t + s) x - vPlus x) (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    have h := killedTimeOrder_eLpNormTendstoOfIntegralSq
      (fun k x => w ε k.1 (t + s) x - vPlus x)
      (fun k : {k : ℝ // 0 < k} => (killedTimeOrder_sliceMemLp U γ ε hε hU.lip hconf B k.1
        (fun r x => w ε k.1 r x) (hw k.1 k.2) (by linarith)).sub hvPlusMem)
      (by simpa [μ] using hvPlusSq)
    simpa [μ] using h
  have hqNorm : Tendsto
      (fun k : {k : ℝ // 0 < k} => eLpNorm
        (fun x => max (w ε k.1 s x - f x) 0) (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    have hqMeas (k : {k : ℝ // 0 < k}) : Measurable
        (fun x : GKEK.Phase d => max (w ε k.1 s x - f x) 0) := by
      have hwk : Measurable (fun x : GKEK.Phase d => w ε k.1 s x) :=
        (hw k.1 k.2).meas.comp (measurable_const.prodMk measurable_id)
      have hf : Measurable f := by
        dsimp [f]
        exact Measurable.indicator measurable_const hBmeas.compl
      exact (hwk.sub hf).max measurable_const
    have hqLe (k : {k : ℝ // 0 < k}) :
        eLpNorm (fun x => max (w ε k.1 s x - f x) 0) (2 : ℝ≥0∞) μ ≤
          eLpNorm (fun x => w ε k.1 s x - vₛ x) (2 : ℝ≥0∞) μ := by
      have hdom : ∀ᵐ x ∂μ,
          ‖max (w ε k.1 s x - f x) 0‖ ≤ |w ε k.1 s x - vₛ x| := by
        filter_upwards [hvₛle] with x hx
        have hsub : w ε k.1 s x - f x ≤ w ε k.1 s x - vₛ x :=
          sub_le_sub_left hx _
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact (max_le_max hsub le_rfl).trans
          (max_le (le_abs_self _) (abs_nonneg _))
      calc
        _ ≤ eLpNorm (fun x => |w ε k.1 s x - vₛ x|) (2 : ℝ≥0∞) μ :=
          eLpNorm_mono_ae_real (hqMeas k).aestronglyMeasurable hdom
        _ = eLpNorm (fun x => w ε k.1 s x - vₛ x) (2 : ℝ≥0∞) μ := by
          apply killedTimeOrder_eLpNormAbs
          exact ((killedTimeOrder_sliceMemLp U γ ε hε hU.lip hconf B k.1
            (fun r x => w ε k.1 r x) (hw k.1 k.2) (le_of_lt hs)).sub hvₛMem).aestronglyMeasurable
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : {k : ℝ // 0 < k} => (0 : ℝ≥0∞))
        atTop (𝓝 0)) herrₛ
      (fun k => by positivity)
      hqLe
  have hcontractNorm : Tendsto
      (fun k : {k : ℝ // 0 < k} => eLpNorm
        (fun x => max (w ε k.1 (t + s) x - w ε k.1 t x) 0)
          (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : {k : ℝ // 0 < k} => (0 : ℝ≥0∞))
        atTop (𝓝 0)) hqNorm
      (fun k => by positivity)
    intro k
    obtain ⟨fₛ, _, _, hfₛ, hshift⟩ :=
      GKEK.Internal.Wells.cauchy_time_translation hdim .forward U hU.lip
        hU.nonneg hconf γ ε hγ hε f (fun _ => 0) (κ k)
        (fun r x => w ε k.1 r x) (hCauchy k) s hs
    have hCmp := GKEK.Internal.Wells.cauchy_comparison hdim .forward U
      hU.lip hU.nonneg hconf γ ε hγ hε
    have hcon := hCmp.2.1 fₛ f (fun _ => 0) (κ k)
      (fun r x => w ε k.1 (r + s) x) (fun r x => w ε k.1 r x)
      hshift (hCauchy k) t ht.le
    have hqEq : eLpNorm (fun x => max (fₛ x - f x) 0) (2 : ℝ≥0∞) μ =
        eLpNorm (fun x => max (w ε k.1 s x - f x) 0) (2 : ℝ≥0∞) μ := by
      apply eLpNorm_congr_ae
      filter_upwards [hfₛ] with x hx
      simp [hx]
    simpa [μ] using hqEq ▸ hcon
  have hPnormBound (k : {k : ℝ // 0 < k}) :
      eLpNorm (fun x => max (vPlus x - vₜ x) 0) (2 : ℝ≥0∞) μ ≤
        eLpNorm (fun x => max (w ε k.1 (t + s) x - w ε k.1 t x) 0)
            (2 : ℝ≥0∞) μ +
          eLpNorm (fun x => w ε k.1 (t + s) x - vPlus x) (2 : ℝ≥0∞) μ +
          eLpNorm (fun x => w ε k.1 t x - vₜ x) (2 : ℝ≥0∞) μ := by
    let p : GKEK.Phase d → ℝ := fun x => max (vPlus x - vₜ x) 0
    let pk : GKEK.Phase d → ℝ := fun x =>
      max (w ε k.1 (t + s) x - w ε k.1 t x) 0
    let ePlus : GKEK.Phase d → ℝ := fun x => w ε k.1 (t + s) x - vPlus x
    let eₜ : GKEK.Phase d → ℝ := fun x => w ε k.1 t x - vₜ x
    have hpStrong : AEStronglyMeasurable p μ := by
      change AEStronglyMeasurable (fun x => max (vPlus x - vₜ x) 0) μ
      exact (hvPlusMem.aestronglyMeasurable.sub hvₜMem.aestronglyMeasurable).sup
        aestronglyMeasurable_const
    have hpPoint (x : GKEK.Phase d) :
        p x ≤ pk x + |ePlus x| + |eₜ x| := by
      dsimp [p, pk, ePlus, eₜ]
      calc
        _ ≤ max (w ε k.1 (t + s) x - w ε k.1 t x) 0 +
            |(vPlus x - vₜ x) -
              (w ε k.1 (t + s) x - w ε k.1 t x)| :=
          killedTimeOrder_maxZero_le _ _
        _ ≤ max (w ε k.1 (t + s) x - w ε k.1 t x) 0 +
            (|w ε k.1 (t + s) x - vPlus x| + |w ε k.1 t x - vₜ x|) := by
          have heq : (vPlus x - vₜ x) -
              (w ε k.1 (t + s) x - w ε k.1 t x) =
                (vPlus x - w ε k.1 (t + s) x) - (vₜ x - w ε k.1 t x) := by ring
          rw [heq]
          have habs : |(vPlus x - w ε k.1 (t + s) x) -
              (vₜ x - w ε k.1 t x)| ≤
              |vPlus x - w ε k.1 (t + s) x| +
                |w ε k.1 t x - vₜ x| := by
            have h := abs_sub_le
              (vPlus x - w ε k.1 (t + s) x) 0
              (vₜ x - w ε k.1 t x)
            simpa using h
          have habs' : |(vPlus x - w ε k.1 (t + s) x) -
              (vₜ x - w ε k.1 t x)| ≤
              |w ε k.1 (t + s) x - vPlus x| +
                |w ε k.1 t x - vₜ x| := by
            calc
              _ ≤ |vPlus x - w ε k.1 (t + s) x| +
                  |w ε k.1 t x - vₜ x| := habs
              _ = _ := by
                rw [abs_sub_comm (vPlus x) (w ε k.1 (t + s) x)]
          have hadd := add_le_add_left habs'
            (max (w ε k.1 (t + s) x - w ε k.1 t x) 0)
          linarith
        _ = max (w ε k.1 (t + s) x - w ε k.1 t x) 0 +
            |w ε k.1 (t + s) x - vPlus x| + |w ε k.1 t x - vₜ x| := by ring
    have hpDom : ∀ᵐ x ∂μ,
        ‖p x‖ ≤ pk x + |ePlus x| + |eₜ x| := by
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact hpPoint x
    have htriangle : eLpNorm (fun x => pk x + |ePlus x| + |eₜ x|)
          (2 : ℝ≥0∞) μ ≤
        eLpNorm pk (2 : ℝ≥0∞) μ + eLpNorm ePlus (2 : ℝ≥0∞) μ +
          eLpNorm eₜ (2 : ℝ≥0∞) μ := by
      calc
        _ ≤ eLpNorm (fun x => pk x + |ePlus x|) (2 : ℝ≥0∞) μ +
            eLpNorm (fun x => |eₜ x|) (2 : ℝ≥0∞) μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ ≤ (eLpNorm pk (2 : ℝ≥0∞) μ +
              eLpNorm (fun x => |ePlus x|) (2 : ℝ≥0∞) μ) +
              eLpNorm (fun x => |eₜ x|) (2 : ℝ≥0∞) μ := by
          gcongr
          exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ = _ := by
          have hPlusAbs : eLpNorm (fun x => |ePlus x|) (2 : ℝ≥0∞) μ =
              eLpNorm ePlus (2 : ℝ≥0∞) μ := by
            have hslice := killedTimeOrder_sliceMemLp U γ ε hε hU.lip hconf B
              k.1 (fun r x => w ε k.1 r x) (hw k.1 k.2)
              (t := t + s) (by linarith)
            exact killedTimeOrder_eLpNormAbs
              (hslice.sub hvPlusMem).aestronglyMeasurable
              (2 : ℝ≥0∞)
          have htAbs : eLpNorm (fun x => |eₜ x|) (2 : ℝ≥0∞) μ =
              eLpNorm eₜ (2 : ℝ≥0∞) μ := by
            have hslice := killedTimeOrder_sliceMemLp U γ ε hε hU.lip hconf B
              k.1 (fun r x => w ε k.1 r x) (hw k.1 k.2)
              (t := t) (le_of_lt ht)
            exact killedTimeOrder_eLpNormAbs
              (hslice.sub hvₜMem).aestronglyMeasurable
              (2 : ℝ≥0∞)
          rw [hPlusAbs, htAbs]
    calc
      _ ≤ eLpNorm (fun x => pk x + |ePlus x| + |eₜ x|) (2 : ℝ≥0∞) μ :=
        eLpNorm_mono_ae_real hpStrong hpDom
      _ ≤ _ := htriangle
  have hsum : Tendsto
      (fun k : {k : ℝ // 0 < k} =>
        eLpNorm (fun x => w ε k.1 (t + s) x - vPlus x) (2 : ℝ≥0∞) μ +
        eLpNorm (fun x => w ε k.1 t x - vₜ x) (2 : ℝ≥0∞) μ +
        eLpNorm (fun x => max (w ε k.1 (t + s) x - w ε k.1 t x) 0)
          (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    simpa [add_assoc, add_left_comm, add_comm] using herrPlus.add herrₜ |>.add hcontractNorm
  have hPzero : eLpNorm (fun x => max (vPlus x - vₜ x) 0) (2 : ℝ≥0∞) μ = 0 := by
    have hle : eLpNorm (fun x => max (vPlus x - vₜ x) 0) (2 : ℝ≥0∞) μ ≤ 0 := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hsum
      intro k
      simpa [add_assoc, add_left_comm, add_comm] using hPnormBound k
    exact le_antisymm hle bot_le
  have hPae : (fun x => max (vPlus x - vₜ x) 0) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hPzero
  have hvOrder : vPlus ≤ᵐ[μ] vₜ := by
    filter_upwards [hPae] with x hx
    by_cases hdiff : 0 ≤ vPlus x - vₜ x
    · have hmax : max (vPlus x - vₜ x) 0 = vPlus x - vₜ x := max_eq_left hdiff
      rw [hmax] at hx
      have : vPlus x - vₜ x = 0 := hx
      linarith
    · have hnonpos : vPlus x - vₜ x ≤ 0 := le_of_not_ge hdiff
      linarith
  filter_upwards [hvOrder, hvPlusEq, hvₜEq] with x hle hEqPlus hEqₜ
  calc
    GKEK.Internal.Assembly.selectedKilledEvolution w ε (t + s) x = vPlus x := hEqPlus.symm
    _ ≤ vₜ x := hle
    _ = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x := hEqₜ

/-- Equation (eq:ek-killed-time-order): the fixed-noise killed survival representative is continuous
on positive-time exterior spacetime, takes values in `[0,1]` there, and decreases with time. -/
theorem killedTimeOrder {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∃ wε : ℝ → GKEK.Phase d → ℝ,
      ContinuousOn (Function.uncurry wε) (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) ∧
      (∀ t > 0, ∀ x ∉ B,
        wε t x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) ∧
      (∀ t > 0, ∀ᵐ x ∂GKEK.gibbs U ε,
        wε t x = ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) ∧
      (∀ t > 0, ∀ x ∉ B, 0 ≤ wε t x ∧ wε t x ≤ 1) ∧
      ∀ s t, 0 < s → 0 < t → ∀ x ∉ B, wε (t + s) x ≤ wε t x := by
  classical
  obtain ⟨wRep, hRepCont, hRepUniform⟩ :=
    GKEK.Internal.Assembly.penaltyLimitLocallyUniformKilled
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  obtain ⟨hZeroBound, hZeroAE, _⟩ :=
    GKEK.Internal.Assembly.penaltyLimitZeroOnTarget
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  have hBclosed := killedTimeOrder_terminalClosed U lam qb B hB
  have hBopen : IsOpen Bᶜ := hBclosed.isOpen_compl
  have hRepEq : ∀ t > 0, ∀ x ∉ B,
      wRep t x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x := by
    intro t ht x hx
    have hRepTendsto : Tendsto
        (fun k : {k : ℝ // 0 < k} => w ε k.1 t x) atTop (𝓝 (wRep t x)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hδ' := hRepUniform {⟨t, x⟩} isCompact_singleton
        (by intro z hz; obtain rfl : z = ⟨t, x⟩ := Set.mem_singleton_iff.mp hz
            exact ⟨ht, hx⟩) δ hδ
      filter_upwards [hδ'] with k hk
      have hk' := hk ⟨t, x⟩ (Set.mem_singleton _)
      simpa [Real.dist_eq] using hk'
    have hAnti : Antitone (fun k : {k : ℝ // 0 < k} => w ε k.1 t x) := by
      intro k₁ k₂ hk
      exact (killedTimeOrder_rateOrder U qa qb hU γ ε hγ hε lam B hB w hw
        hk t ht x).2
    have hBdd : BddBelow
        (Set.range (fun k : {k : ℝ // 0 < k} => w ε k.1 t x)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨k, rfl⟩
      exact (killedTimeOrder_rateOrder U qa qb hU γ ε hγ hε lam B hB w hw
        (show k.1 ≤ k.1 by rfl) t ht x).1
    have hInfTendsto : Tendsto
        (fun k : {k : ℝ // 0 < k} => w ε k.1 t x) atTop
        (𝓝 (GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)) := by
      simpa [GKEK.Internal.Assembly.selectedKilledEvolution] using
        (tendsto_atTop_ciInf hAnti hBdd)
    exact tendsto_nhds_unique hRepTendsto hInfTendsto
  let wε : ℝ → GKEK.Phase d → ℝ := fun t x => if x ∈ B then 0 else wRep t x
  have hCont : ContinuousOn (Function.uncurry wε)
      (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := by
    refine hRepCont.congr ?_
    intro z hz
    have hzB : z.2 ∉ B := by simpa using hz.2
    simp [Function.uncurry, wε, hzB]
  have hSliceCont (t : ℝ) (ht : 0 < t) : ContinuousOn (wε t) Bᶜ := by
    have hmap : MapsTo (fun x : GKEK.Phase d => (t, x)) Bᶜ
        (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := by
      intro x hx
      exact ⟨ht, hx⟩
    have h := hCont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    change ContinuousOn (fun x : GKEK.Phase d => wε t x) Bᶜ at h
    exact h
  have hSelCont (t : ℝ) (ht : 0 < t) :
      ContinuousOn (fun x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) Bᶜ := by
    refine (hSliceCont t ht).congr ?_
    intro x hx
    have hxB : x ∉ B := by simpa using hx
    change GKEK.Internal.Assembly.selectedKilledEvolution w ε t x = wε t x
    rw [← hRepEq t ht x hxB]
    simp [wε, hxB]
  have hBounds (t : ℝ) (ht : 0 < t) :
      ∀ x ∉ B, 0 ≤ GKEK.Internal.Assembly.selectedKilledEvolution w ε t x ∧
        GKEK.Internal.Assembly.selectedKilledEvolution w ε t x ≤ 1 := by
    obtain ⟨v, hvMem, hvEq, _hvSq, hvRange⟩ :=
      GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht
    have hRange : ∀ᵐ x ∂GKEK.gibbs U ε,
        0 ≤ GKEK.Internal.Assembly.selectedKilledEvolution w ε t x ∧
          GKEK.Internal.Assembly.selectedKilledEvolution w ε t x ≤ 1 := by
      filter_upwards [hvEq, hvRange] with x hxEq hxRange
      simpa [← hxEq] using hxRange
    have hnonneg := killedTimeOrder_continuousOn_nonneg_of_gibbsAE U ε hU.lip
      Bᶜ hBopen (fun x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)
      (hSelCont t ht) (by filter_upwards [hRange] with x hx; exact hx.1)
    have hleOne := killedTimeOrder_continuousOn_nonneg_of_gibbsAE U ε hU.lip
      Bᶜ hBopen
      (fun x => 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)
      (continuousOn_const.sub (hSelCont t ht))
      (by filter_upwards [hRange] with x hx; linarith [hx.2])
    intro x hx
    exact ⟨hnonneg x hx, sub_nonneg.mp (hleOne x hx)⟩
  have hTimeAE (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ wε t x - wε (t + s) x := by
    have hSelected := killedTimeOrder_limitAEOrder
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw s t hs ht
    filter_upwards [hSelected] with x hx
    by_cases hxB : x ∈ B
    · simp [wε, hxB]
    · have hPlus := hRepEq (t + s) (by linarith) x hxB
      have htEq := hRepEq t ht x hxB
      simp only [wε, ite_eq_right hxB]
      rw [htEq, hPlus]
      exact sub_nonneg.mpr hx
  refine ⟨wε, hCont, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    simp [wε, hx, hRepEq t ht x hx]
  · intro t ht
    filter_upwards [hZeroAE t ht] with x hx
    by_cases hxB : x ∈ B
    · calc
        wε t x = 0 := by simp [wε, hxB]
        _ = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x := (hx hxB).symm
    · simpa [wε, hxB, GKEK.Internal.Assembly.selectedKilledEvolution] using
        hRepEq t ht x hxB
  · intro t ht x hx
    have hwEq : wε t x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x := by
      simp [wε, hx, hRepEq t ht x hx]
    rw [hwEq]
    exact hBounds t ht x hx
  · intro s t hs ht x hx
    have hDiffCont : ContinuousOn (fun y => wε t y - wε (t + s) y) Bᶜ :=
      (hSliceCont t ht).sub (hSliceCont (t + s) (by linarith))
    have hDiff := killedTimeOrder_continuousOn_nonneg_of_gibbsAE U ε hU.lip
      Bᶜ hBopen (fun y => wε t y - wε (t + s) y) hDiffCont (hTimeAE s t hs ht)
    exact sub_nonneg.mp (hDiff x hx)

end GKEK.Internal.Assembly

end
