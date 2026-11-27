/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparisonOrderedAbsorption

/-! # Fixed-time selection of the killed evolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Assembly

private instance instAssemblySelectedKilledGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem selectedKilledEvolution_terminalMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) : MeasurableSet B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, rfl⟩
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hdelta : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hfirst : Continuous (fun x : GKEK.Phase d => ‖x.q - qb‖ ^ 2) :=
    (continuous_norm.comp hdelta).pow 2
  have hptilt : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add (hdelta.const_smul θ)
  have hsecond : Continuous (fun x : GKEK.Phase d =>
      ‖x.p + θ • (x.q - qb)‖ ^ 2) := (continuous_norm.comp hptilt).pow 2
  exact (isClosed_le (hfirst.add hsecond) continuous_const).measurableSet

private theorem selectedKilledEvolution_confinement {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hle : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

private theorem selectedKilledEvolution_positiveDimension {d : ℕ}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (hU : GKEK.Standing U qa qb) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hU.ne (Subsingleton.elim _ _)

private theorem selectedKilledEvolution_volumeRestrict_le_smulGibbs {d : ℕ}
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

private theorem selectedKilledEvolution_densityContinuous {d : ℕ}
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

private theorem selectedKilledEvolution_continuousNonnegativeOfGibbsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : Continuous f)
    (hAE : 0 ≤ᵐ[GKEK.gibbs U ε] f) : ∀ x, 0 ≤ f x := by
  have hDensityMeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    have hexp : Measurable (fun x : GKEK.Phase d =>
        Real.exp (-GKEK.ham U x / ε)) :=
      (Real.continuous_exp.comp (hham.neg.div_const ε)).measurable
    have hden : Measurable (GKEK.gibbsDensity U ε) := by
      change Measurable (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
      exact hexp
    exact ENNReal.measurable_ofReal.comp hden
  have hDensityNe (x : GKEK.Phase d) :
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    simpa [GKEK.gibbsDensity] using Real.exp_pos (-GKEK.ham U x / ε)
  have hAEvolume : 0 ≤ᵐ[volume] f := by
    have hAEwith : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal
        (GKEK.gibbsDensity U ε x)), 0 ≤ f x := by
      change ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x at hAE
      simpa [GKEK.gibbs, GKEK.gibbsDensity] using hAE
    have hAE' := (ae_withDensity_iff hDensityMeas).mp hAEwith
    filter_upwards [hAE'] with x hx
    exact hx (hDensityNe x)
  intro x
  by_contra hx
  have hxneg : f x < 0 := lt_of_not_ge hx
  let S : Set (GKEK.Phase d) := {y | f y < 0}
  have hSopen : IsOpen S := isOpen_lt hf continuous_const
  have hxS : x ∈ S := hxneg
  have hSpos : 0 < volume S := hSopen.measure_pos volume ⟨x, hxS⟩
  have hSzero : volume S = 0 := by
    have hnot : ∀ᵐ y ∂volume, y ∉ S := by
      filter_upwards [hAEvolume] with y hy
      exact not_lt.mpr hy
    exact (measure_eq_zero_iff_ae_notMem).2 hnot
  exact (ne_of_gt hSpos) hSzero

private theorem selectedKilledEvolution_spacetimeVolumeRestrict_le_smulGibbs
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
      (selectedKilledEvolution_densityContinuous U ε hUlip).continuousOn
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
    have hPdom := selectedKilledEvolution_volumeRestrict_le_smulGibbs U ε a P ha hP hρ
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

private theorem selectedKilledEvolution_gradientMemLp {d : ℕ}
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

private theorem selectedKilledEvolution_gradPCoord {d : ℕ}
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

private theorem selectedKilledEvolution_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (selectedKilledEvolution_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem selectedKilledEvolution_gradPZeroOff {d : ℕ}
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

private theorem selectedKilledEvolution_tsupportOfZeroOff {α β : Type*}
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

private theorem selectedKilledEvolution_phaseMkSelf {d : ℕ}
    (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem selectedKilledEvolution_differentialCongr {d : ℕ}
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
      simpa [selectedKilledEvolution_phaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [selectedKilledEvolution_phaseMkSelf] using hc.tendsto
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

private theorem selectedKilledEvolution_gradPSmooth {d : ℕ}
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
    exact selectedKilledEvolution_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

set_option linter.style.haveILetI false in
private theorem selectedKilledEvolution_locallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instAssemblySelectedKilledFiniteVolumeForLocalIntegrability :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem penalizedSolution_to_kineticCauchySolution {d : ℕ}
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
  letI instAssemblySelectedKilledGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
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
    haveI instAssemblySelectedKilledStripFinite :
        IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
      hStripFinite T hT
    refine ⟨⟨hT, hdata' T hT⟩, ?_, hSol.init, ?_, ?_, ?_, ?_⟩
    · apply memLp_top_of_bound hSol.meas.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
      exact hC z.1 hz.1.1 z.2
    · rcases hSol.grad with ⟨G, hGmeas, hGenergy, hGweak⟩
      let Gsp : ℝ × GKEK.Phase d → GKEK.Pos d := Function.uncurry G
      have hGmem := selectedKilledEvolution_gradientMemLp U ε T Gsp hT hGmeas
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
        haveI instAssemblySelectedKilledFiniteVolumeForGraph :
            IsFiniteMeasure (volume.restrict K) :=
          ⟨by simpa using hK.measure_lt_top⟩
        apply MemLp.of_bound hSol.meas.aestronglyMeasurable C
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        exact hC z.1 (le_of_lt (hKD hz).1.1) z.2
      have hGlocal : GKEK.LocallyMemLpOn volume D Gsp := by
        intro K hK hKD
        obtain ⟨a, ha, hdom⟩ := selectedKilledEvolution_spacetimeVolumeRestrict_le_smulGibbs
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
          (selectedKilledEvolution_gradPSmooth φ hφ.1).continuous
        have hGradSupport : tsupport (GKEK.gradP φ) ⊆ K :=
          selectedKilledEvolution_tsupportOfZeroOff
            (fun z hz => selectedKilledEvolution_gradPZeroOff φ z hz)
        have hGradZero : ∀ z ∉ D, GKEK.gradP φ z = 0 := by
          intro z hz
          exact image_eq_zero_of_notMem_tsupport
            (fun hz' => hz (hφD (hGradSupport hz')))
        have hφZero : ∀ z ∉ D, φ z = 0 := by
          intro z hz
          exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφD hz'))
        have huLoc := selectedKilledEvolution_locallyIntegrableOfLocallyMemLp
          D hDopen (Function.uncurry w) hWlocal
        have hGLoc := selectedKilledEvolution_locallyIntegrableOfLocallyMemLp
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
                (selectedKilledEvolution_gradPComponent φ z i)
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
        rcases selectedKilledEvolution_differentialCongr ψm ψ z hlocal with
          ⟨hdt, hq, hp, hlap⟩
        have hadj : GKEK.adjOp U γ ε ψm z = GKEK.adjOp U γ ε ψ z := by
          unfold GKEK.adjOp
          rw [hq, hp, hlap]
        have hval : ψm z = ψ z := hlocal.self_of_nhds
        simp [Am, A, hdt, hadj, hval]
      have hAzero (z : ℝ × GKEK.Phase d) (hz : T ≤ z.1) : Am z = 0 := by
        have hlocal := hlocalAbove z hz
        rcases selectedKilledEvolution_differentialCongr ψm (fun _ => 0) z hlocal with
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

/-- Equation (eq:ek-selected-killed-evolution). At every positive noise and positive time, the
frozen penalized solutions converge almost everywhere to their canonical rate infimum. -/
theorem selectedKilledEvolution_limit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ ε > 0, ∀ k > 0,
      GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ ε > 0, ∀ t > 0,
      ∀ᵐ x ∂GKEK.gibbs U ε,
        Filter.Tendsto
          (fun k : {k : ℝ // 0 < k} => w ε k.1 t x)
          atTop (nhds (GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)) := by
  intro ε hε t ht
  have _hlevel := hlevel
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ (k : {k : ℝ // 0 < k}) : GKEK.Phase d → ℝ :=
    fun x => k.1 * B.indicator (fun _ => 1) x
  have hconf := selectedKilledEvolution_confinement U qa qb hU
  have hdim := selectedKilledEvolution_positiveDimension hU
  have hBmeas := selectedKilledEvolution_terminalMeasurable U lam qb B hB
  have hCauchy (k : {k : ℝ // 0 < k}) :
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg
        hconf γ hγ ε hε f g (κ k) (fun s x => w ε k.1 s x) := by
    exact penalizedSolution_to_kineticCauchySolution U B γ ε k.1
      (fun s x => w ε k.1 s x) hU.lip hU.nonneg hconf hγ hε k.2 hBmeas
      (hw ε hε k.1 k.2)
  have hf_nonneg : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x := by
    filter_upwards [] with x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hg_nonneg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z := by
    filter_upwards [] with z
    simp [g]
  have hSliceCont (k : {k : ℝ // 0 < k}) :
      Continuous (fun y : GKEK.Phase d => w ε k.1 t y) := by
    have hsol := hw ε hε k.1 k.2
    have hmap : MapsTo (fun y : GKEK.Phase d => (t, y)) Set.univ
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro y _
      exact ⟨ht, Set.mem_univ _⟩
    have hcontOn := hsol.cont.comp
      (continuous_const.prodMk continuous_id).continuousOn hmap
    change ContinuousOn (fun y : GKEK.Phase d => w ε k.1 t y) Set.univ at hcontOn
    exact continuousOn_univ.mp hcontOn
  filter_upwards [] with x
  have hratePair (k₁ k₂ : {k : ℝ // 0 < k}) (hk : k₁.1 ≤ k₂.1) :
      0 ≤ w ε k₁.1 t x ∧ w ε k₂.1 t x ≤ w ε k₁.1 t x := by
    have hκ_order : ∀ᵐ y ∂GKEK.gibbs U ε, κ k₁ y ≤ κ k₂ y := by
      filter_upwards [] with y
      by_cases hy : y ∈ B <;> simp [κ, hy, hk]
    have hcmp := GKEK.Internal.Wells.cauchy_ordered_absorption hdim .forward U
      hU.lip hU.nonneg hconf γ ε hγ hε f g (κ k₂) (κ k₁)
      (fun s y => w ε k₂.1 s y) (fun s y => w ε k₁.1 s y)
      hf_nonneg hg_nonneg hκ_order (hCauchy k₂) (hCauchy k₁)
    have hnonnegAE := hcmp.2.2.1 t ht.le
    have horderAE := hcmp.2.2.2 t ht.le
    have hnonneg := selectedKilledEvolution_continuousNonnegativeOfGibbsAE U ε
      hU.lip (fun y => w ε k₁.1 t y) (hSliceCont k₁) hnonnegAE x
    have hdiffAE : 0 ≤ᵐ[GKEK.gibbs U ε]
        (fun y => w ε k₁.1 t y - w ε k₂.1 t y) := by
      filter_upwards [horderAE] with y hy
      exact sub_nonneg.mpr hy
    have hdiff := selectedKilledEvolution_continuousNonnegativeOfGibbsAE U ε
      hU.lip (fun y => w ε k₁.1 t y - w ε k₂.1 t y)
      ((hSliceCont k₁).sub (hSliceCont k₂)) hdiffAE x
    exact ⟨hnonneg, sub_nonneg.mp hdiff⟩
  have hanti : Antitone (fun k : {k : ℝ // 0 < k} => w ε k.1 t x) := by
    intro k₁ k₂ hk
    exact (hratePair k₁ k₂ hk).2
  have hbounded : BddBelow (Set.range (fun k : {k : ℝ // 0 < k} => w ε k.1 t x)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨k, rfl⟩
    exact (hratePair k k le_rfl).1
  simpa [GKEK.Internal.Assembly.selectedKilledEvolution] using
    (tendsto_atTop_ciInf hanti hbounded)

end GKEK.Internal.Assembly

end
