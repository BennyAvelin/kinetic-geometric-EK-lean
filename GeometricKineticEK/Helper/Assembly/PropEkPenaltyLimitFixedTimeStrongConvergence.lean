/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedKilledEvolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Fixed-time strong convergence of the penalized killed evolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian Distributions

namespace GKEK.Internal.Assembly

private instance instAssemblyPenaltyLimitGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem penaltyLimitFixedTimeTerminalMeasurable {d : ℕ}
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

private theorem penaltyLimitFixedTimePositiveDimension {d : ℕ}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (hU : GKEK.Standing U qa qb) : 0 < d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hU.ne (Subsingleton.elim _ _)

/-- The fixed time strong convergence step in the proof of Proposition (prop:ek-penalty-limit):
complete the supplied solution slice at the fixed noise to a family defined at every positive noise,
so the selected-evolution limit theorem applies without changing the given slice. -/
theorem penaltyLimitFixedTimeSelectedLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ t > 0, ∀ᵐ x ∂GKEK.gibbs U ε,
      Filter.Tendsto (fun k : {k : ℝ // 0 < k} => w ε k.1 t x)
        atTop (nhds (GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)) := by
  classical
  obtain ⟨wExist, hwExist⟩ := GKEK.Internal.Assembly.killedEvolution_exists
    (penaltyLimitFixedTimePositiveDimension hU) U qa qb hU γ hγ lam hlevel B hB
  let wAll : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ := fun ε' k =>
    if ε' = ε then w ε k else wExist ε' k
  have hwAll : ∀ ε' > 0, ∀ k > 0,
      GKEK.IsPenalizedSolution U γ ε' B k (wAll ε' k) := by
    intro ε' hε' k hk
    by_cases he : ε' = ε
    · subst ε'
      simpa [wAll] using hw k hk
    · simpa [wAll, he] using hwExist ε' hε' k hk
  have hlim := GKEK.Internal.Assembly.selectedKilledEvolution_limit
    U qa qb hU γ hγ lam hlevel B hB wAll hwAll ε hε
  intro t ht
  simpa [wAll, GKEK.Internal.Assembly.selectedKilledEvolution] using hlim t ht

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


set_option linter.style.haveILetI false in
private theorem penaltyLimitZeroKineticCauchySolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (B : Set (GKEK.Phase d)) (γ ε k : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (hB : MeasurableSet B) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0 hConf γ hγ ε hε
      (fun _ => 0) (fun _ => 0) (fun x => k * B.indicator (fun _ => 1) x)
      (fun _ _ => 0) := by
  classical
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  let u : ℝ → GKEK.Phase d → ℝ := fun _ _ => 0
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hB)
  have hκbound : ∀ x, |κ x| ≤ k := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, abs_of_pos hk]
    · simp [κ, hx, hk.le]
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, hk.le]
    · simp [κ, hx]
  have hdata (T : ℝ) (hT : 0 < T) :
      GKEK.IsBoundedKineticCauchyData T f g κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change MemLp f ⊤ (volume.restrict Set.univ)
      exact MemLp.zero
    · change MemLp g ⊤ (volume.restrict (Ioo 0 T ×ˢ Set.univ))
      exact MemLp.zero
    · change MemLp κ ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hκmeas.aestronglyMeasurable k
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hκbound x
    · filter_upwards [] with x
      exact hκnonneg x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun x : {x // x ∈ Set.univ} => f x.1)
    exact measurable_const
  · change Measurable (fun x : {x // x ∈ Set.univ} => κ x.1)
    exact hκmeas.comp measurable_subtype_coe
  · change Measurable (fun z : {z // z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g z.1)
    exact measurable_const
  · change GKEK.EssentiallyBoundedOn volume Set.univ f
    change MemLp f ⊤ (volume.restrict Set.univ)
    exact MemLp.zero
  · change GKEK.EssentiallyBoundedOn volume Set.univ κ
    exact (hdata 1 (by norm_num)).2.2.1
  · change GKEK.EssentiallyBoundedOn volume
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g
    change MemLp g ⊤ (volume.restrict (Ioi 0 ×ˢ Set.univ))
    exact MemLp.zero
  · filter_upwards [] with x
    exact hκnonneg x
  · intro T hT
    have hdataT := hdata T hT
    refine ⟨⟨hT, hdataT⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact MemLp.zero
    · filter_upwards [] with x
      rfl
    · refine ⟨(fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)), ?_, ?_, ?_⟩
      · change MemLp (Function.uncurry u) 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
        exact MemLp.zero
      · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
        exact MemLp.zero
      · refine ⟨isOpen_Ioo.prod isOpen_univ, aestronglyMeasurable_const,
          ?_, ?_, ?_⟩
        · intro K hK hKD
          change MemLp (Function.uncurry u) 2 (volume.restrict K)
          exact MemLp.zero
        · intro K hK hKD
          change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d))
            2 (volume.restrict K)
          exact MemLp.zero
        · intro φ hφ hφD i
          change (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
            (0 : ℝ) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
            -∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
              (0 : ℝ) * φ z ∂volume
          simp
    · intro t ht
      change MemLp (fun _ : GKEK.Phase d => (0 : ℝ)) 2 (GKEK.gibbs U ε)
      exact MemLp.zero
    · intro t₀ ht₀
      have hfun : (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε) =
          fun _ => (0 : ℝ) := by
        funext t
        simp [u]
      rw [hfun]
      exact tendsto_const_nhds
    · intro ψ hψ
      simp

private theorem penaltyLimitFixedTimeNonnegative {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ t > 0, ∀ k > 0, ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ w ε k t x := by
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hU.coercive with ⟨c, hc, C, hbound⟩
    refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
    intro q
    calc
      c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C := by
        exact sub_le_sub_left (le_max_left C 0) _
      _ ≤ U q := hbound q
  have hd : 1 ≤ d := by
    have hpos := penaltyLimitFixedTimePositiveDimension hU
    omega
  have hBmeas := penaltyLimitFixedTimeTerminalMeasurable U lam qb B hB
  have hcomparison := GKEK.Internal.Wells.cauchy_comparison hd .forward U
    hU.lip hU.nonneg hConf γ ε hγ hε
  intro t ht k hk
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hzero := penaltyLimitZeroKineticCauchySolution U B γ ε k
    hγ hε hk hU.lip hU.nonneg hConf hBmeas
  have hsolution := penalizedSolution_to_kineticCauchySolution U B γ ε k
    (w ε k) hU.lip hU.nonneg hConf hγ hε hk hBmeas (hw k hk)
  have horder := hcomparison.1 (fun _ : GKEK.Phase d => 0)
    (Bᶜ.indicator (fun _ => 1)) (fun _ : ℝ × GKEK.Phase d => 0)
    (fun _ : ℝ × GKEK.Phase d => 0) κ (fun _ _ => 0) (w ε k)
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Bᶜ <;> simp [hx])
    (Filter.Eventually.of_forall fun _ => le_rfl)
    hzero hsolution t ht.le
  filter_upwards [horder] with x hx
  simpa using hx

set_option linter.style.haveILetI false in
private theorem penaltyLimitConstantOneMomentumPartialEqLineDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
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
      z + t • direction = (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e =
    lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem penaltyLimitConstantOneConstantWeakGradient {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D (fun _ => a) (fun _ => 0) := by
  refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKD
    haveI instAssemblyPenaltyLimitFixedConstantFunctionFinite :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const a
  · intro K hK hKD
    haveI instAssemblyPenaltyLimitFixedConstantGradientFinite :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const 0
  · intro ψ hψ hψD i
    let v : ℝ × GKEK.Phase d :=
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    let φ : 𝓓(⟨D, hD⟩, ℝ) := ⟨ψ, hψ.1, hψ.2, hψD⟩
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
        (fun _ : ℝ × GKEK.Phase d => a) (fun _ => (0 : ℝ)) v :=
      TauCeti.hasWeakLineDerivOn_const a
    have hid := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hleft := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => a) φ v
    have hright := TauCeti.setIntegral_smul_eq_integral_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) φ
    have hidSet := hid
    rw [← hleft, ← hright] at hidSet
    have hid' : ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume =
        -∫ z in D, ψ z * (0 : ℝ) ∂volume := by
      change (∫ z in D, lineDeriv ℝ ψ z v * a ∂volume) =
        -(∫ z in D, ψ z * (0 : ℝ) ∂volume) at hidSet
      exact hidSet
    have hpartial : ∀ z, GKEK.spacetimeMomentumPartial ψ i z = lineDeriv ℝ ψ z v := by
      intro z
      simpa only [v] using penaltyLimitConstantOneMomentumPartialEqLineDeriv ψ hψ.1 i z
    calc
      ∫ z in D, (fun _ : ℝ × GKEK.Phase d => a) z *
          GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            change a * GKEK.spacetimeMomentumPartial ψ i z = _
            rw [hpartial z]
            ring
      _ = -∫ z in D, ψ z * (0 : ℝ) ∂volume := hid'
      _ = -∫ z in D, (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) z i * ψ z ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        simp

private theorem penaltyLimitConstantOneTimePartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hψ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem penaltyLimitConstantOneTimePartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.dT ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
  have hdiff := selectedKilledEvolution_differentialCongr ψ (fun _ => (0 : ℝ)) z hlocal
  simpa [GKEK.dT] using hdiff.1

set_option linter.style.haveILetI false in
private theorem penaltyLimitConstantOneTimeDerivativeProductZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) (hT : 0 < T)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∫ t in Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε ∂volume = 0 := by
  let μ := GKEK.gibbs U ε
  let ν := (volume.restrict (Ioo 0 T)).prod μ
  let f : ℝ × GKEK.Phase d → ℝ := GKEK.dT ψ
  haveI instAssemblyPenaltyLimitFixedTimeGibbsFinite : IsFiniteMeasure μ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hUlip hConf
  haveI instAssemblyPenaltyLimitFixedTimeStripFinite : IsFiniteMeasure ν := by
    dsimp [ν, μ]
    exact GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  haveI instAssemblyPenaltyLimitFixedTimeProductLocallyFinite : IsLocallyFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hsupport : tsupport f ⊆ tsupport ψ := by
    change closure (Function.support f) ⊆ tsupport ψ
    apply closure_minimal
    · intro z hz
      by_contra hzψ
      exact hz (penaltyLimitConstantOneTimePartialZeroOutside ψ z hzψ)
    · exact isClosed_tsupport ψ
  have hcompact : HasCompactSupport f := by
    change IsCompact (tsupport f)
    exact hψ.2.of_isClosed_subset (isClosed_tsupport (f := f)) hsupport
  have hcont : Continuous f := (penaltyLimitConstantOneTimePartialContDiff ψ hψ.1).continuous
  have hfint : Integrable f ν := hcont.integrable_of_hasCompactSupport hcompact
  have htime (x : GKEK.Phase d) :
      ∫ t in Ioo 0 T, f (t, x) ∂volume = 0 := by
    let line : ℝ → ℝ := fun t => ψ (t, x)
    have hlineCont : ContDiff ℝ ∞ line := hψ.1.comp (contDiff_id.prodMk contDiff_const)
    have hlineDerivInt : IntervalIntegrable (deriv line) volume 0 T :=
      hlineCont.continuous_deriv (by norm_num) |>.intervalIntegrable 0 T
    have hend (s : ℝ) (hs : s = 0 ∨ s = T) : line s = 0 := by
      by_contra hne
      have hz : (s, x) ∈ Function.support ψ := Function.mem_support.mpr hne
      have hstrip := hψD (subset_tsupport ψ hz)
      rcases hs with rfl | rfl
      · exact (not_lt_of_ge le_rfl) hstrip.1.1
      · exact (not_lt_of_ge le_rfl) hstrip.1.2
    calc
      ∫ t in Ioo 0 T, f (t, x) ∂volume =
          ∫ t in Ioc 0 T, f (t, x) ∂volume := integral_Ioc_eq_integral_Ioo.symm
      _ = ∫ t in 0..T, f (t, x) ∂volume :=
        (intervalIntegral.integral_of_le hT.le).symm
      _ = line T - line 0 := by
        calc
          _ = ∫ t in 0..T, deriv line t ∂volume := by
            apply intervalIntegral.integral_congr
            intro t ht
            rfl
          _ = line T - line 0 :=
            intervalIntegral.integral_deriv_eq_sub
              (fun t ht => hlineCont.differentiable (by norm_num) t) hlineDerivInt
      _ = 0 := by rw [hend T (Or.inr rfl), hend 0 (Or.inl rfl), sub_self]
  calc
    ∫ t in Ioo 0 T, ∫ x, f (t, x) ∂μ ∂volume = ∫ z, f z ∂ν :=
      (integral_prod f hfint).symm
    _ = ∫ x, ∫ t in Ioo 0 T, f (t, x) ∂volume ∂μ := integral_prod_symm f hfint
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with x
      exact htime x

private theorem penaltyLimitConstantOnePhaseSliceTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  refine ⟨hψ.1.comp (by fun_prop), ?_⟩
  change IsCompact (tsupport (fun x : GKEK.Phase d => ψ (t, x)))
  have hK : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
  let slice : GKEK.Phase d → ℝ × GKEK.Phase d := fun x => (t, x)
  have hsupport : tsupport (fun x : GKEK.Phase d => ψ (t, x)) ⊆
      Prod.snd '' tsupport ψ := by
    intro x hx
    have hpull : x ∈ slice ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hK.of_isClosed_subset
    (isClosed_tsupport (f := fun x : GKEK.Phase d => ψ (t, x))) hsupport

private theorem penaltyLimitConstantOneTimePartialTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest (GKEK.dT ψ) := by
  refine ⟨penaltyLimitConstantOneTimePartialContDiff ψ hψ.1, ?_⟩
  change IsCompact (tsupport (GKEK.dT ψ))
  apply hψ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.dT ψ))
  change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    exact hz (penaltyLimitConstantOneTimePartialZeroOutside ψ z hnot)
  · exact isClosed_tsupport ψ

private theorem penaltyLimitConstantOneCompactNormBound {α : Type*}
    [TopologicalSpace α] [T2Space α] {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : α → β) (hf : Continuous f) (hK : IsCompact (tsupport f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  let K : Set α := tsupport f
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
    have hdist : dist (f x) 0 ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
    simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)
  · have hzero : f x = 0 := by
      by_contra hne
      have hxSupport : x ∈ Function.support f := Function.mem_support.mpr hne
      exact hx (by simpa [K] using subset_tsupport f hxSupport)
    simp [hzero, le_max_right R 0]

set_option linter.style.haveILetI false in
private theorem penaltyLimitConstantOneSupersolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k) (hT : 0 < T)
    (hUlip : LocallyLipschitz U) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) :
    GKEK.IsKineticCauchySupersolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) (fun _ _ => 1) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let one : ℝ → GKEK.Phase d → ℝ := fun _ _ => 1
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let μ := GKEK.gibbs U ε
  let ν := (volume.restrict (Ioo 0 T)).prod μ
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
  haveI instAssemblyPenaltyLimitFixedOneGibbsFinite : IsFiniteMeasure μ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite U ε hε hUlip hConf
  haveI instAssemblyPenaltyLimitFixedOneStripFinite : IsFiniteMeasure ν := by
    dsimp [ν, μ]
    exact GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  have hκMeas : Measurable κ := measurable_const.mul
    (Measurable.indicator measurable_const hB)
  have hκBound : ∀ x, |κ x| ≤ k := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx, abs_of_pos hk, hk.le]
  have hκNonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx, hk.le]
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => (1 : ℝ))
      (fun _ : ℝ × GKEK.Phase d => 0) κ := by
    refine ⟨?_, MemLp.zero, ?_, ?_⟩
    · exact memLp_top_const 1
    · change MemLp κ ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hκBound x
    · filter_upwards [] with x
      exact hκNonneg x
  have hBound : GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry one) := by
    change MemLp (Function.uncurry one) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact memLp_top_const 1
  have hWeakGradient := penaltyLimitConstantOneConstantWeakGradient D hD 1
  have hGraph : GKEK.KineticCauchyGraphSpace U ε T one := by
    refine ⟨fun _ => 0, ?_, ?_, hWeakGradient⟩
    · change MemLp (Function.uncurry one) 2 ν
      exact memLp_const 1
    · exact MemLp.zero
  have hL2 : GKEK.KineticL2ContinuousOnStrip U ε T one := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact memLp_const 1
    · intro t ht
      have hzero : (fun r : ℝ => ∫ x, (one r x - one t x) ^ 2 ∂μ) = fun _ => 0 := by
        funext r
        simp [one]
      rw [hzero]
      exact tendsto_const_nhds
  have hadmissible : GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun _ => 1) (fun _ => 0) κ one := by
    refine ⟨hT, hdata, hBound, hGraph, hL2, ?_⟩
    filter_upwards [] with x
    rfl
  refine ⟨hadmissible, ?_⟩
  intro ψ hψ hψD hψNonneg
  have hψBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |ψ z| ≤ C := by
    obtain ⟨C, hC, hbound⟩ :=
      penaltyLimitConstantOneCompactNormBound ψ hψ.1.continuous hψ.2
    refine ⟨C, hC, ?_⟩
    intro z
    simpa [Real.norm_eq_abs] using hbound z
  obtain ⟨C, hC, hψBound⟩ := hψBound
  let source : ℝ × GKEK.Phase d → ℝ := fun z => κ z.2 * ψ z
  have hsourceMeas : Measurable source :=
    (hκMeas.comp measurable_snd).mul hψ.1.continuous.measurable
  have hsourceInt : Integrable source ν := by
    apply Integrable.of_bound hsourceMeas.aestronglyMeasurable (k * C)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hκBound z.2) (hψBound z) (abs_nonneg _) hk.le
  have hDtest := penaltyLimitConstantOneTimePartialTest ψ hψ
  have hDproductInt : Integrable (GKEK.dT ψ) ν := by
    have hcompact : HasCompactSupport (GKEK.dT ψ) := hDtest.2
    exact hDtest.1.continuous.integrable_of_hasCompactSupport hcompact
  have hDtimeInt : Integrable
      (fun t => ∫ x, GKEK.dT ψ (t, x) ∂μ) (volume.restrict (Ioo 0 T)) :=
    hDproductInt.integral_prod_left
  have hsourceTimeInt : Integrable
      (fun t => ∫ x, source (t, x) ∂μ) (volume.restrict (Ioo 0 T)) :=
    hsourceInt.integral_prod_left
  have htimeZero := penaltyLimitConstantOneTimeDerivativeProductZero
    U ε T hε hUlip hConf hT ψ hψ hψD
  have hOpZero (t : ℝ) :
      ∫ x, GKEK.adjOp U γ ε ψ (t, x) ∂μ = 0 := by
    let χ : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    have hχ := penaltyLimitConstantOnePhaseSliceTest ψ hψ t
    have hIBP := GKEK.Internal.Cauchy.lionsWeightedIntegrationByParts
      U γ ε hγ hε hUlip (fun _ => (1 : ℝ)) χ contDiff_const
      hχ
    convert hIBP.2 using 1
    apply integral_congr_ae
    filter_upwards [] with x
    rfl
  have hOpInt (t : ℝ) : Integrable (fun x => GKEK.adjOp U γ ε ψ (t, x)) μ := by
    let χ : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    let Lχ : GKEK.Phase d → ℝ := fun x =>
      GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => χ z.2) (0, x)
    have hχ := penaltyLimitConstantOnePhaseSliceTest ψ hψ t
    have hLsupport : Function.support Lχ ⊆ tsupport χ := by
      intro x hx
      by_contra hxχ
      have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hxχ
      have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)]
          fun _ => (0 : ℝ) :=
        hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
      have hdiff := selectedKilledEvolution_differentialCongr
        (fun z : ℝ × GKEK.Phase d => χ z.2) (fun _ => (0 : ℝ)) (0, x) hlocal
      have hzero : Lχ x = 0 := by
        dsimp [Lχ, GKEK.gibbsAdjointTestOperator]
        rw [GKEK.adjOp, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2]
        simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
      exact (Function.mem_support.mp hx) hzero
    have hOpBounds := GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
      U γ ε hγ hε hUlip (tsupport χ) hχ.2
    obtain ⟨_, _hCOp, hbound⟩ := hOpBounds.2
    have hLInt := (hbound .forward χ (hχ.1.of_le (by norm_num))).2.2
      (fun _ => (1 : ℝ)) continuous_const (Or.inr hLsupport)
    have hLInt' : Integrable Lχ μ := by
      simpa [Lχ, GKEK.gibbsAdjointTestOperator] using hLInt
    have heq : Lχ = fun x => GKEK.adjOp U γ ε ψ (t, x) := by
      funext x
      rfl
    rw [heq] at hLInt'
    exact hLInt'
  have hsourceNonneg (t : ℝ) : 0 ≤ ∫ x, source (t, x) ∂μ := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (hκNonneg x) (hψNonneg (t, x))
  have hphase (t : ℝ) :
      ∫ x, one t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + source (t, x)) ∂μ =
        -(∫ x, GKEK.dT ψ (t, x) ∂μ) + ∫ x, source (t, x) ∂μ := by
    have hdtTest := penaltyLimitConstantOneTimePartialTest ψ hψ
    have hdtSlice := penaltyLimitConstantOnePhaseSliceTest (GKEK.dT ψ) hdtTest t
    have hdtInt : Integrable (fun x => GKEK.dT ψ (t, x)) μ :=
      hdtSlice.1.continuous.integrable_of_hasCompactSupport hdtSlice.2
    have hsourceSliceInt : Integrable (fun x => source (t, x)) μ := by
      have hsection : Measurable (fun x : GKEK.Phase d => source (t, x)) :=
        hsourceMeas.comp (measurable_const.prodMk measurable_id)
      apply Integrable.of_bound hsection.aestronglyMeasurable (k * C)
      filter_upwards [] with x
      change |κ x * ψ (t, x)| ≤ k * C
      rw [abs_mul]
      exact mul_le_mul (hκBound x) (hψBound (t, x)) (abs_nonneg _) hk.le
    have hopInt := hOpInt t
    have hopZero := hOpZero t
    have hminus :
        ∫ x, (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)) ∂μ =
          -(∫ x, GKEK.dT ψ (t, x) ∂μ) -
            ∫ x, GKEK.adjOp U γ ε ψ (t, x) ∂μ := by
      calc
        _ = (∫ x, -GKEK.dT ψ (t, x) ∂μ) +
            ∫ x, -GKEK.adjOp U γ ε ψ (t, x) ∂μ := integral_add hdtInt.neg hopInt.neg
        _ = _ := by rw [integral_neg, integral_neg]; ring
    calc
      _ = ∫ x, (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)) +
          source (t, x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [one, source]
      _ = (∫ x, -GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) ∂μ) +
          ∫ x, source (t, x) ∂μ := integral_add (hdtInt.neg.sub hopInt) hsourceSliceInt
      _ = _ := by rw [hminus, hopZero]; ring
  have hweakLhs :
      (∫ t in Ioo 0 T, ∫ x, one t x *
        (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + source (t, x))
          ∂μ ∂volume) = ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := by
    calc
      _ = ∫ t in Ioo 0 T,
          (-(∫ x, GKEK.dT ψ (t, x) ∂μ) + ∫ x, source (t, x) ∂μ) ∂volume := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hphase t
      _ = -(∫ t in Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂μ ∂volume) +
          ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := by
            have hAdd := integral_add hDtimeInt.neg hsourceTimeInt
            calc
              _ = (∫ t in Ioo 0 T, -(∫ x, GKEK.dT ψ (t, x) ∂μ) ∂volume) +
                  ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := hAdd
              _ = _ := by rw [integral_neg]
      _ = _ := by rw [htimeZero]; simp
  calc
    _ = ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := hweakLhs
    _ ≥ 0 := by
      apply integral_nonneg
      intro t
      exact hsourceNonneg t
    _ = ∫ t in Ioo 0 T, ∫ x,
        (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (t, x) * ψ (t, x) ∂μ ∂volume := by simp


private theorem penaltyLimitCauchySolutionToSubsolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0 hConf
      γ hγ ε hε f g κ u) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T f g κ u := by
  have huT := hu.2.2.2.2.2.2.2 T hT
  refine ⟨⟨huT.data.1, huT.data.2, huT.bounded, huT.graph,
    ⟨huT.slice_L2, huT.cont_L2⟩, huT.initial⟩, ?_⟩
  intro ψ hψ hψD _hψNonneg
  have hterminal : Disjoint (tsupport ψ)
      ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hzSupport hzTerminal
    have hzT : z.1 = T := by simpa using hzTerminal.1
    have hztop := (Set.mem_Ioo.mp (hψD hzSupport).1).2
    rw [hzT] at hztop
    exact (lt_irrefl T) hztop
  have hweak := huT.weak ψ ⟨hψ, hterminal⟩
  have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
    have hzero (x : GKEK.Phase d) : ψ (0, x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact (not_lt_of_ge le_rfl) (hψD hz).1.1
    apply integral_eq_zero_of_ae
    filter_upwards [] with x
    simp [hzero x]
  rw [hweak, hinitial]
  simp

private theorem penaltyLimitFixedTimeUpperBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ t > 0, ∀ k > 0, ∀ᵐ x ∂GKEK.gibbs U ε, w ε k t x ≤ 1 := by
  classical
  have hBmeas := penaltyLimitFixedTimeTerminalMeasurable U lam qb B hB
  rcases hU.coercive with ⟨c, hc, C, hcoercive⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
    intro q
    calc
      c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C :=
        sub_le_sub_left (le_max_left C 0) _
      _ ≤ U q := hcoercive q
  have hConfBound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := hConf
  have hd : 1 ≤ d := by
    have hdpos := penaltyLimitFixedTimePositiveDimension hU
    omega
  have hSolution (k : ℝ) (hk : 0 < k) :
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg
        hConfBound γ hγ ε hε
        (Bᶜ.indicator (fun _ => (1 : ℝ))) (fun _ => 0)
        (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) (w ε k) :=
    penalizedSolution_to_kineticCauchySolution U B γ ε k (w ε k)
      hU.lip hU.nonneg hConfBound hγ hε hk hBmeas (hw k hk)
  intro t ht k hk
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t ∈ Icc 0 T := by
    refine ⟨le_of_lt ht, ?_⟩
    dsimp [T]
    linarith
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let absorption : GKEK.Phase d → ℝ :=
    fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  have hsolution := hSolution k hk
  have hsub := penaltyLimitCauchySolutionToSubsolution U hU.lip hU.nonneg
    hConfBound γ ε T hγ hε hT f g absorption (w ε k) hsolution
  have hone := penaltyLimitConstantOneSupersolution U γ ε k T
    hγ hε hk hT hU.lip hConf B hBmeas
  have hfOne : ∀ᵐ x ∂GKEK.gibbs U ε, f x ≤ 1 := by
    filter_upwards [] with x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hgOrder : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod
      (GKEK.gibbs U ε)), g z ≤ 0 := by
    filter_upwards [] with z
    rfl
  have hUpper := GKEK.Internal.Cauchy.pdeKineticEvolutionComparison hd U γ ε T
    hγ hε hT hU.lip hU.nonneg hConf f (fun _ => (1 : ℝ)) g g
    absorption (w ε k) (fun _ _ => (1 : ℝ)) hsub hone hfOne hgOrder
  exact hUpper t htT

set_option linter.style.haveILetI false in
private theorem penaltyLimitFixedTimeStrongConvergenceOfRange {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (t : ℝ) (ht : 0 < t)
    (hUpper : ∀ k, 0 < k → ∀ᵐ x ∂GKEK.gibbs U ε,
      w ε k t x ≤ 1) :
    ∃ v : GKEK.Phase d → ℝ,
      MemLp v 2 (GKEK.gibbs U ε) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε,
        v x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) ∧
      Filter.Tendsto
        (fun k : {k : ℝ // 0 < k} =>
          ∫ x, (w ε k.1 t x - v x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (nhds 0) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ v x ∧ v x ≤ 1) := by
  let v : GKEK.Phase d → ℝ :=
    GKEK.Internal.Assembly.selectedKilledEvolution w ε t
  have hlim := penaltyLimitFixedTimeSelectedLimit U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw t ht
  let kseq : ℕ → {k : ℝ // 0 < k} :=
    fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hkseq : Tendsto kseq atTop atTop := by
    apply tendsto_atTop.2
    intro a
    obtain ⟨N, hN⟩ := exists_nat_gt a.1
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    apply Subtype.coe_le_coe.mpr
    change a.1 ≤ (n : ℝ) + 1
    exact (le_trans hN.le (le_trans hn' (le_add_of_nonneg_right (by norm_num))))
  have hRangeV : ∀ᵐ x ∂GKEK.gibbs U ε, v x ∈ Set.Icc 0 1 := by
    have hRangeSeq : ∀ᵐ x ∂GKEK.gibbs U ε, ∀ n : ℕ,
        0 ≤ w ε (kseq n).1 t x ∧ w ε (kseq n).1 t x ≤ 1 := by
      rw [ae_all_iff]
      intro n
      filter_upwards [penaltyLimitFixedTimeNonnegative U qa qb hU γ ε hγ hε
          lam hlevel B hB w hw t ht (kseq n).1 (kseq n).2,
          hUpper (kseq n).1 (kseq n).2] with x hnonneg hupper
      exact ⟨hnonneg, hupper⟩
    filter_upwards [hlim, hRangeSeq] with x hx hxRange
    apply isClosed_Icc.mem_of_tendsto (hx.comp hkseq)
    filter_upwards [] with n
    exact hxRange n
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
      rcases hU.coercive with ⟨c, hc, C, hbound⟩
      refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
      intro q
      calc
        c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C := by
          exact sub_le_sub_left (le_max_left C 0) _
        _ ≤ U q := hbound q
    have hd : 1 ≤ d := by
      have hdpos := penaltyLimitFixedTimePositiveDimension hU
      omega
    exact (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
      hd U ε hε hU.lip hU.nonneg hconf).1
  haveI instAssemblyPenaltyLimitFiniteGibbs : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hmass
  haveI instAssemblyPenaltyLimitRateCountable :
      IsCountablyGenerated (atTop : Filter {k : ℝ // 0 < k}) := by
    have hBasis : HasBasis (atTop : Filter {k : ℝ // 0 < k})
        (fun n : ℕ => True) (fun n => Set.Ici (kseq n)) :=
      (atTop_basis (α := {k : ℝ // 0 < k})).to_hasBasis
        (fun a _ => by
          obtain ⟨N, hN⟩ := exists_nat_gt a.1
          refine ⟨N, trivial, Ici_subset_Ici.mpr ?_⟩
          apply Subtype.coe_le_coe.mpr
          change a.1 ≤ (N : ℝ) + 1
          exact le_trans hN.le (le_add_of_nonneg_right (by norm_num)))
        (fun n _ => ⟨kseq n, trivial, Subset.rfl⟩)
    exact (⟨hBasis, to_countable _⟩ : HasCountableBasis (atTop : Filter _)
      (fun n : ℕ => True) (fun n => Set.Ici (kseq n))).isCountablyGenerated
  have hseq : ∀ᵐ x ∂GKEK.gibbs U ε,
      Tendsto (fun n : ℕ => w ε (kseq n).1 t x) atTop (nhds (v x)) := by
    filter_upwards [hlim] with x hx
    exact hx.comp hkseq
  have hsliceMeas (k : {k : ℝ // 0 < k}) :
      Measurable (fun x => w ε k.1 t x) := by
    have hm := (hw k.1 k.2).meas
    exact hm.comp (measurable_const.prodMk measurable_id)
  have hvMeas : AEStronglyMeasurable v (GKEK.gibbs U ε) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hsliceMeas (kseq n)).aestronglyMeasurable) hseq
  have hvBound : ∀ᵐ x ∂GKEK.gibbs U ε, ‖v x‖ ≤ 1 := by
    filter_upwards [hRangeV] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hvMem : MemLp v 2 (GKEK.gibbs U ε) :=
    MemLp.of_bound hvMeas 1 hvBound
  let F : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ :=
    fun k x => (w ε k.1 t x - v x) ^ 2
  have hFMeas : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
      AEStronglyMeasurable (F k) (GKEK.gibbs U ε) := by
    filter_upwards [] with k
    exact ((hsliceMeas k).aestronglyMeasurable.sub hvMeas).pow 2
  have hFBound : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
      ∀ᵐ x ∂GKEK.gibbs U ε, ‖F k x‖ ≤ 1 := by
    filter_upwards [] with k
    filter_upwards [penaltyLimitFixedTimeNonnegative U qa qb hU γ ε hγ hε
        lam hlevel B hB w hw t ht k.1 k.2, hUpper k.1 k.2, hRangeV]
      with x hnonneg hupper hvx
    dsimp [F]
    have hdiff : |w ε k.1 t x - v x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hnonneg, hupper, hvx.1, hvx.2]
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      (w ε k.1 t x - v x) ^ 2 = |w ε k.1 t x - v x| ^ 2 := by rw [sq_abs]
      _ ≤ (1 : ℝ) ^ 2 := by gcongr
      _ = 1 := by norm_num
  have hFLimit : ∀ᵐ x ∂GKEK.gibbs U ε,
      Tendsto (fun k : {k : ℝ // 0 < k} => F k x) atTop (nhds 0) := by
    filter_upwards [hlim] with x hx
    have hdiff : Tendsto
        (fun k : {k : ℝ // 0 < k} => w ε k.1 t x - v x)
        atTop (nhds 0) := by
      simpa [v] using hx.sub_const (v x)
    have hsq := (continuousAt_id.pow 2).tendsto.comp hdiff
    simpa [F, Function.comp_def] using hsq
  have hconst : Integrable (fun _ : GKEK.Phase d => (1 : ℝ))
      (GKEK.gibbs U ε) := integrable_const 1
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : GKEK.Phase d => (1 : ℝ)) hFMeas hFBound hconst hFLimit
  refine ⟨v, hvMem, ?_, ?_, hRangeV⟩
  · filter_upwards [] with x
    rfl
  · simpa [F] using hDCT

/-- The fixed time strong convergence step in the proof of Proposition (prop:ek-penalty-limit): the
penalized killed evolutions converge strongly at every positive time to the selected
almost-everywhere limit, which has values in `[0,1]`. -/
theorem penaltyLimitFixedTimeStrongConvergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ t > 0, ∃ v : GKEK.Phase d → ℝ,
      MemLp v 2 (GKEK.gibbs U ε) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε,
        v x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) ∧
      Filter.Tendsto
        (fun k : {k : ℝ // 0 < k} =>
          ∫ x, (w ε k.1 t x - v x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (nhds 0) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ v x ∧ v x ≤ 1) := by
  intro t ht
  exact penaltyLimitFixedTimeStrongConvergenceOfRange U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw t ht
    (fun k hk => penaltyLimitFixedTimeUpperBound U qa qb hU γ ε hγ hε
      lam hlevel B hB w hw t ht k hk)

end GKEK.Internal.Assembly

end
