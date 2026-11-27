/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyKilledEnergy
public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingHolder
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution

/-! # Positive-time regularity for penalized killed evolutions

The positive time regularity step in the proof of Proposition (prop:ek-penalty-limit). -/

set_option linter.style.haveILetI false

@[expose] public section

namespace GKEK.Internal.Assembly

open MeasureTheory Set Topology
open scoped ENNReal ContDiff Laplacian

private theorem penaltyLimitPositiveTimeRegularity_diffCongr {d : ℕ}
    (ψ φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hEq : ψ =ᶠ[𝓝 z] φ) :
    GKEK.dT ψ z = GKEK.dT φ z ∧ GKEK.gradQ ψ z = GKEK.gradQ φ z ∧
      GKEK.gradP ψ z = GKEK.gradP φ z ∧ GKEK.lapP ψ z = GKEK.lapP φ z := by
  have htime : (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => φ (t, z.2)) := by
    have hcont : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    exact hEq.comp_tendsto (by simpa using hcont.tendsto)
  have hq : (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => φ (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hcont : ContinuousAt
        (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hmap : Filter.Tendsto (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hcont.tendsto
    exact hEq.comp_tendsto hmap
  have hp : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hcont : ContinuousAt
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hmap : Filter.Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hcont.tendsto
    exact hEq.comp_tendsto hmap
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => ψ (t, z.2)) z.1 = _
    exact htime.deriv_eq
  · change gradient (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem penaltyLimitPositiveTimeRegularity_dTSupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.dT ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : ψ =ᶠ[𝓝 z] (0 : ℝ × GKEK.Phase d → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hlocal
    have hzero : GKEK.dT (0 : ℝ × GKEK.Phase d → ℝ) z = 0 := by simp [GKEK.dT]
    have hne : GKEK.dT ψ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne (hcongr.1.trans hzero)
  · exact isClosed_tsupport (f := ψ)

private theorem penaltyLimitPositiveTimeRegularity_adjOpSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.adjOp U γ ε ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.adjOp U γ ε ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : ψ =ᶠ[𝓝 z] (0 : ℝ × GKEK.Phase d → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hlocal
    have hzero : GKEK.adjOp U γ ε (0 : ℝ × GKEK.Phase d → ℝ) z = 0 := by
      simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP, gradient]
    have hne : GKEK.adjOp U γ ε ψ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    apply hne
    unfold GKEK.adjOp
    rw [hcongr.2.1, hcongr.2.2.1, hcongr.2.2.2]
    exact hzero
  · exact isClosed_tsupport (f := ψ)

private theorem penaltyLimitPositiveTimeRegularity_locallyIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (B : Set (GKEK.Phase d)) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    LocallyIntegrableOn (Function.uncurry u) D (volume.prod volume) := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  obtain ⟨C, hC⟩ := hu.bdd
  intro K hKD hK
  have hbound : ∀ᵐ z ∂(volume.prod volume).restrict K,
      ‖Function.uncurry u z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have htime := (hDpos (hKD hz)).1
    rw [Real.norm_eq_abs]
    exact hC z.1 htime.le z.2
  exact Measure.integrableOn_of_bounded (by
    simpa using hK.measure_lt_top.ne) hu.meas.aestronglyMeasurable hbound

private theorem penaltyLimitPositiveTimeRegularity_weightedGradientMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (B : Set (GKEK.Phase d))
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (T : ℝ) (hT : 0 ≤ T) :
    MemLp (Function.uncurry (Classical.choose hu.grad)) (2 : ℝ≥0∞)
      ((volume.restrict (Set.Icc 0 T)).prod (GKEK.gibbs U ε)) := by
  let G := Classical.choose hu.grad
  have hgrad := Classical.choose_spec hu.grad
  have hmeas : Measurable (Function.uncurry G) := hgrad.1
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Set.Icc 0 T)).prod (GKEK.gibbs U ε)
  set_option linter.style.haveILetI false in
  letI instPositiveTimeWeightedGradientGibbsSF : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hnormMeas : Measurable (fun z : ℝ × GKEK.Phase d =>
      ‖Function.uncurry G z‖ₑ ^ 2) := by
    fun_prop
  have hlin : ∫⁻ z, ‖Function.uncurry G z‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [lintegral_prod _ hnormMeas.aemeasurable]
    simpa [G, μ] using (hgrad.2.1 T hT)
  have hsqMeas : Measurable (fun z : ℝ × GKEK.Phase d =>
      ‖Function.uncurry G z‖ ^ 2) := by
    fun_prop
  have hsqInt : Integrable
      (fun z : ℝ × GKEK.Phase d => ‖Function.uncurry G z‖ ^ 2) μ := by
    refine ⟨hsqMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hEq : (fun z : ℝ × GKEK.Phase d => ENNReal.ofReal
          ‖(‖Function.uncurry G z‖ ^ 2 : ℝ)‖) =
        (fun z => ‖Function.uncurry G z‖ₑ ^ 2) := by
      funext z
      simp [ENNReal.ofReal_pow]
    simpa only [hEq] using hlin
  change MemLp (Function.uncurry G) (2 : ℝ≥0∞) μ
  exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hsqInt

private theorem penaltyLimitPositiveTimeRegularity_densityLowerOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let m : ℝ := Real.exp (-(max M 0) / ε)
  have hm : 0 < m := Real.exp_pos _
  refine ⟨m, hm, ?_⟩
  intro x hx
  have henergy : GKEK.ham U x ≤ max M 0 := by
    calc
      GKEK.ham U x ≤ |GKEK.ham U x| := le_abs_self _
      _ ≤ M := hM x hx
      _ ≤ max M 0 := le_max_left _ _
  have hexp : -(max M 0) / ε ≤ -GKEK.ham U x / ε := by
    apply (div_le_div_iff_of_pos_right hε).2
    linarith
  dsimp [m, GKEK.gibbsDensity]
  exact Real.exp_le_exp.mpr hexp

private theorem penaltyLimitPositiveTimeRegularity_volumeLeGibbsOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε m : ℝ) (hm : 0 < m)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict K ≤ (ENNReal.ofReal m)⁻¹ • (GKEK.gibbs U ε).restrict K := by
  let ρ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hpoint : (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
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

private theorem penaltyLimitPositiveTimeRegularity_gradientMemLpOnRectangle {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (B : Set (GKEK.Phase d))
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (hLip : LocallyLipschitz U) (hε : 0 < ε)
    (T : ℝ) (hT : 0 ≤ T) (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    MemLp (Function.uncurry (Classical.choose hu.grad)) (2 : ℝ≥0∞)
      (volume.restrict (Set.Icc 0 T ×ˢ K)) := by
  let μt : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let μg : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let μweighted : Measure (ℝ × GKEK.Phase d) := μt.prod μg
  let μrect : Measure (ℝ × GKEK.Phase d) := volume.restrict (Set.Icc 0 T ×ˢ K)
  set_option linter.style.haveILetI false in
  letI instPositiveTimeRectangleGibbsSF : SFinite μg := by
    dsimp [μg, GKEK.gibbs]
    infer_instance
  have hWeighted : MemLp (Function.uncurry (Classical.choose hu.grad))
      (2 : ℝ≥0∞) μweighted := by
    simpa [μt, μg, μweighted] using
      penaltyLimitPositiveTimeRegularity_weightedGradientMemLp U γ ε k B u hu T hT
  obtain ⟨m, hm, hρ⟩ :=
    penaltyLimitPositiveTimeRegularity_densityLowerOnCompact U ε hε hLip K hK
  have hVolLe : volume.restrict K ≤
      (ENNReal.ofReal m)⁻¹ • μg.restrict K :=
    penaltyLimitPositiveTimeRegularity_volumeLeGibbsOnCompact U ε m hm K hK hρ
  have hc : (ENNReal.ofReal m)⁻¹ ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hrectEq : μrect = μt.prod (volume.restrict K) := by
    dsimp [μrect, μt]
    calc
      volume.restrict (Set.Icc 0 T ×ˢ K) =
          (volume.prod volume).restrict (Set.Icc 0 T ×ˢ K) := by
            rw [Measure.volume_eq_prod]
      _ = (volume.restrict (Set.Icc 0 T)).prod (volume.restrict K) :=
        (Measure.prod_restrict _ _).symm
  have hMempProd : MemLp (Function.uncurry (Classical.choose hu.grad))
      (2 : ℝ≥0∞) (μt.prod (μg.restrict K)) :=
    hWeighted.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hMeasureLe : μrect ≤
      (ENNReal.ofReal m)⁻¹ •
        (μt.prod (μg.restrict K)) := by
    calc
      μrect = μt.prod (volume.restrict K) := hrectEq
      _ ≤ μt.prod ((ENNReal.ofReal m)⁻¹ • μg.restrict K) :=
        Measure.prod_mono le_rfl hVolLe
      _ = (ENNReal.ofReal m)⁻¹ • (μt.prod (μg.restrict K)) :=
        by rw [Measure.prod_smul_right]
  have hScaled := hMempProd.smul_measure hc
  have hResult := hScaled.mono_measure hMeasureLe
  simpa [μrect] using hResult

private theorem penaltyLimitPositiveTimeRegularity_gradientLocallyMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (B : Set (GKEK.Phase d))
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (hLip : LocallyLipschitz U) (hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d))
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    GKEK.LocallyMemLpOn volume D
      (Function.uncurry (Classical.choose hu.grad)) := by
  intro K hK hKD
  let Kt : Set ℝ := Prod.fst '' K
  let Kp : Set (GKEK.Phase d) := Prod.snd '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hKp : IsCompact Kp := hK.image continuous_snd
  obtain ⟨M, hM⟩ := hKt.bddAbove
  let T : ℝ := max M 1
  have hT : 0 ≤ T := le_trans (by norm_num) (le_max_right M 1)
  have hKsubset : K ⊆ Set.Icc 0 T ×ˢ Kp := by
    intro z hz
    have hzpos := hDpos (hKD hz)
    have hzt : z.1 ∈ Kt := ⟨z, hz, rfl⟩
    refine ⟨⟨(Set.mem_Ioi.mp hzpos.1).le, ?_⟩, ⟨z, hz, rfl⟩⟩
    calc
      z.1 ≤ M := hM hzt
      _ ≤ max M 1 := le_max_left _ _
  have hrect := penaltyLimitPositiveTimeRegularity_gradientMemLpOnRectangle
    U γ ε k B u hu hLip hε T hT Kp hKp
  exact hrect.mono_measure (Measure.restrict_mono_set volume hKsubset)

set_option linter.style.haveILetI false in
private theorem penaltyLimitPositiveTimeRegularity_valueLocallyMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (B : Set (GKEK.Phase d))
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (D : Set (ℝ × GKEK.Phase d))
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    GKEK.LocallyMemLpOn volume D (Function.uncurry u) := by
  obtain ⟨C, hC⟩ := hu.bdd
  let C' : ℝ := max C 0
  intro K hK hKD
  letI instPositiveTimeValueFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  apply MemLp.of_bound
    (hu.meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C'
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have htime := (hDpos (hKD hz)).1
  have hbound := hC z.1 htime.le z.2
  exact le_trans hbound (le_max_left C 0)

private theorem penaltyLimitPositiveTimeRegularity_gradPCoord {d : ℕ}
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

private theorem penaltyLimitPositiveTimeRegularity_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (penaltyLimitPositiveTimeRegularity_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem penaltyLimitPositiveTimeRegularity_gradPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) :=
    (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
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
    exact (WithLp.contDiff_ofLp.comp contDiff_snd).snd
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hp contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact penaltyLimitPositiveTimeRegularity_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem penaltyLimitPositiveTimeRegularity_gradPZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradP ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hlocal
  have hzero : GKEK.gradP (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
    simp [GKEK.gradP]
  exact hcongr.2.2.1.trans hzero

private theorem penaltyLimitPositiveTimeRegularity_gradQZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradQ ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hlocal
  have hzero : GKEK.gradQ (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
    simp [GKEK.gradQ]
  exact hcongr.2.1.trans hzero

private theorem penaltyLimitPositiveTimeRegularity_kineticTransportZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.kineticTransport ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hlocal
  have hzero : GKEK.kineticTransport (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
    simp [GKEK.kineticTransport, GKEK.dT, GKEK.gradQ]
  change GKEK.dT ψ z + inner ℝ z.2.p (GKEK.gradQ ψ z) = 0
  rw [hcongr.1, hcongr.2.1]
  simp [GKEK.dT, GKEK.gradQ]

private theorem penaltyLimitPositiveTimeRegularity_testZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : ψ z = 0 := by
  exact image_eq_zero_of_notMem_tsupport hz

private theorem penaltyLimitPositiveTimeRegularity_weakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hIBP⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact huLoc K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have heq := hIBP φ hφ hφU i
    have hleft : ∫ z in U, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in V, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
      rw [show GKEK.spacetimeMomentumPartial φ i z = GKEK.gradP φ z i by
        exact (penaltyLimitPositiveTimeRegularity_gradPComponent φ z i).symm,
        penaltyLimitPositiveTimeRegularity_gradPZeroOff φ z hzφ]
      simp
    have hright : ∫ z in U, G z i * φ z ∂volume =
        ∫ z in V, G z i * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
      rw [penaltyLimitPositiveTimeRegularity_testZeroOff φ z hzφ]
      simp
    rw [hleft, hright] at heq
    exact heq

private theorem penaltyLimitPositiveTimeRegularity_weakSolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (hEq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
      -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
        -γ * ε * ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume) :
    GKEK.IsWeakSolution V
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B s f := by
  have hGV := penaltyLimitPositiveTimeRegularity_weakGradientRestrict
    hU hV hVU f G hG
  have hEqV : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ V →
      -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in V, inner ℝ
          ((fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z (G z))
          (GKEK.gradP φ z) ∂volume +
          ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
    intro φ hφ hφV
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have heq := hEq φ hφ hφU
    have htransport : ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
        ∫ z in V, f z * GKEK.kineticTransport φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
      rw [penaltyLimitPositiveTimeRegularity_kineticTransportZeroOff φ z hzφ]
      simp
    have hsource : ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume =
        ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
      rw [penaltyLimitPositiveTimeRegularity_testZeroOff φ z hzφ]
      simp
    have hdiff : ∫ z in V, inner ℝ
          ((fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z (G z))
          (GKEK.gradP φ z) ∂volume =
        γ * ε * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      rw [show (fun z => inner ℝ
          ((fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z (G z))
          (GKEK.gradP φ z)) =
          (fun z => (γ * ε) * inner ℝ (G z) (GKEK.gradP φ z)) by
        funext z
        simp [inner_smul_left]]
      rw [integral_const_mul]
    have hgradInt : ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume =
        ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
      rw [penaltyLimitPositiveTimeRegularity_gradPZeroOff φ z hzφ]
      simp
    have hdiffNeg : -γ * ε * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume =
        -∫ z in V, inner ℝ
          ((fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z (G z))
          (GKEK.gradP φ z) ∂volume := by
      calc
        -γ * ε * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume =
            -(γ * ε * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by ring
        _ = -∫ z in V, inner ℝ
            ((fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z (G z))
            (GKEK.gradP φ z) ∂volume := by rw [← hdiff]
    calc
      -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by
            rw [← htransport]
      _ = -γ * ε * ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := heq
      _ = -∫ z in V, inner ℝ
          ((fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z (G z))
          (GKEK.gradP φ z) ∂volume +
          ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
            rw [hsource, hgradInt]
            exact (by rw [hdiffNeg])
  refine ⟨?_, ?_⟩
  · refine ⟨G, hGV, ?_⟩
    intro φ hφ hφV hnonneg
    exact (hEqV φ hφ hφV).le
  · refine ⟨G, hGV, ?_⟩
    intro φ hφ hφV hnonneg
    exact (hEqV φ hφ hφV).ge

private theorem penaltyLimitPositiveTimeRegularity_localEquationRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation U γ ε B s f G) :
    GKEK.KineticLocalWeakEquation V γ ε B s f G := by
  rcases hEq with ⟨hG, hBG, hs, htest⟩
  refine ⟨penaltyLimitPositiveTimeRegularity_weakGradientRestrict hU hV hVU f G hG,
    hBG.mono_set hVU, hs.mono_set hVU, ?_⟩
  intro φ hφ hφV
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have htransport : ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
      ∫ z in V, f z * GKEK.kineticTransport φ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
    rw [penaltyLimitPositiveTimeRegularity_kineticTransportZeroOff φ z hzφ]
    simp
  have hdiff : ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume =
      ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
    rw [penaltyLimitPositiveTimeRegularity_gradPZeroOff φ z hzφ]
    simp
  have hsource : ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume =
      ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hmem => hz.2 (hφV hmem)
    rw [penaltyLimitPositiveTimeRegularity_testZeroOff φ z hzφ]
    simp
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
    _ = -γ * ε * ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := htest φ hφ hφU
    _ = -γ * ε * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by rw [hdiff, hsource]

private theorem penaltyLimitPositiveTimeRegularity_openCylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hq' : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) := by
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hp' : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) := hp.sub continuous_const
  change IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r}
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hq') continuous_const).inter
        (isOpen_lt (continuous_norm.comp hp') continuous_const)))

private theorem penaltyLimitPositiveTimeRegularity_cylinderMeasurable {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hq' : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) := by
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hp' : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  change MeasurableSet {z : ℝ × GKEK.Phase d |
    z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
        ‖z.2.p - z₀.2.p‖ < r}
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (continuous_norm.comp hq').measurable measurable_const).inter
        (measurableSet_lt (continuous_norm.comp hp').measurable measurable_const)))

private theorem penaltyLimitPositiveTimeRegularity_kineticCylinderHOfLocal {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (V K : Set (ℝ × GKEK.Phase d)) (hV : IsOpen V)
    (hOopen : IsOpen (GKEK.kineticOpenCylinder r hr z₀))
    (hOsub : GKEK.kineticOpenCylinder r hr z₀ ⊆ V)
    (hQsubK : GKEK.kineticCylinder r hr z₀ ⊆ K)
    (hK : IsCompact K) (hKV : K ⊆ V)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn V u G) :
    GKEK.IsKineticCylinderH r hr z₀ u := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hIBP⟩
  have huK : MemLp u (2 : ℝ≥0∞) (volume.restrict K) := huLoc K hK hKV
  have hGK : MemLp G (2 : ℝ≥0∞) (volume.restrict K) := hGLoc K hK hKV
  have huQ : MemLp u (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    huK.mono_measure (Measure.restrict_mono_set volume hQsubK)
  have hGQ : MemLp G (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder r hr z₀)) :=
    hGK.mono_measure (Measure.restrict_mono_set volume hQsubK)
  have hGopen := penaltyLimitPositiveTimeRegularity_weakGradientRestrict
    hV hOopen hOsub u G ⟨hV, hGmeas, huLoc, hGLoc, hIBP⟩
  exact ⟨G, huQ, hGQ, hGopen⟩

private theorem penaltyLimitPositiveTimeRegularity_gradPTsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) : tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.gradP ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hzero := penaltyLimitPositiveTimeRegularity_gradPZeroOff ψ z hnot
    have hne : GKEK.gradP ψ z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

set_option linter.style.haveILetI false in
private theorem penaltyLimitPositiveTimeRegularity_locallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β) (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  letI instPositiveTimeLocalFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem penaltyLimitPositiveTimeRegularity_weakGradient {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (huLocal : GKEK.LocallyMemLpOn volume D u)
    (hGLocal : GKEK.LocallyMemLpOn volume D G)
    (hGmeas : AEStronglyMeasurable G (volume.restrict D))
    (hFrozen : ∀ ψ, GKEK.IsTest ψ → tsupport ψ ⊆ D →
      ∫ z, u z • GKEK.gradP ψ z ∂volume = -∫ z, ψ z • G z ∂volume) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  refine ⟨hD, hGmeas, huLocal, hGLocal, ?_⟩
  intro ψ hψ hψD i
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hgradSmooth : ContDiff ℝ ∞ (GKEK.gradP ψ) :=
    penaltyLimitPositiveTimeRegularity_gradPSmooth ψ hψ.1
  have hgradCont : Continuous (GKEK.gradP ψ) := hgradSmooth.continuous
  have hgradSupport : tsupport (GKEK.gradP ψ) ⊆ K :=
    penaltyLimitPositiveTimeRegularity_gradPTsupport ψ
  have hψzero : ∀ z ∉ D, ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψD hz'))
  have hgradzero : ∀ z ∉ D, GKEK.gradP ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψD (hgradSupport hz')))
  have huLI := penaltyLimitPositiveTimeRegularity_locallyIntegrableOfLocallyMemLp D hD u huLocal
  have hGLI := penaltyLimitPositiveTimeRegularity_locallyIntegrableOfLocallyMemLp D hD G hGLocal
  have hleftLI : LocallyIntegrableOn
      (fun z => u z • GKEK.gradP ψ z) D volume :=
    LocallyIntegrableOn.smul_continuousOn hD.isLocallyClosed huLI
      hgradCont.continuousOn
  have hrightLI : LocallyIntegrableOn (fun z => ψ z • G z) D volume :=
    LocallyIntegrableOn.continuousOn_smul hD.isLocallyClosed hGLI
      hψ.1.continuous.continuousOn
  have hleftOn : IntegrableOn (fun z => u z • GKEK.gradP ψ z) K volume :=
    hleftLI.integrableOn_compact_subset hψD hK
  have hrightOn : IntegrableOn (fun z => ψ z • G z) K volume :=
    hrightLI.integrableOn_compact_subset hψD hK
  have hleftSupport : Function.support (fun z => u z • GKEK.gradP ψ z) ⊆ K :=
    (subset_tsupport _).trans
      (tsupport_smul_subset_right u (GKEK.gradP ψ) |>.trans hgradSupport)
  have hrightSupport : Function.support (fun z => ψ z • G z) ⊆ K :=
    (subset_tsupport _).trans (tsupport_smul_subset_left ψ G)
  have hleftInt : Integrable (fun z => u z • GKEK.gradP ψ z) volume :=
    (integrableOn_iff_integrable_of_support_subset hleftSupport).mp hleftOn
  have hrightInt : Integrable (fun z => ψ z • G z) volume :=
    (integrableOn_iff_integrable_of_support_subset hrightSupport).mp hrightOn
  have hvec := hFrozen ψ ⟨hψ.1, hψ.2⟩ hψD
  have hcoord : ∫ z, u z * GKEK.gradP ψ z i ∂volume =
      -∫ z, ψ z * G z i ∂volume := by
    have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hvec
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hleftInt,
      ← ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hrightInt] at hproj
    simpa [EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hleftD : ∫ z, u z * GKEK.gradP ψ z i ∂volume =
      ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
    calc
      ∫ z, u z * GKEK.gradP ψ z i ∂volume =
          ∫ z in D, u z * GKEK.gradP ψ z i ∂volume := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
            intro z hz
            simp [hgradzero z hz]
      _ = ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            exact congrArg (fun a : ℝ => u z * a)
              (penaltyLimitPositiveTimeRegularity_gradPComponent ψ z i)
  have hrightD : ∫ z, ψ z * G z i ∂volume =
      ∫ z in D, G z i * ψ z ∂volume := by
    calc
      ∫ z, ψ z * G z i ∂volume = ∫ z, G z i * ψ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = ∫ z in D, G z i * ψ z ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        intro z hz
        simp [hψzero z hz]
  rw [hleftD, hrightD] at hcoord
  simpa only [smul_eq_mul, mul_comm] using hcoord

private theorem penaltyLimitPositiveTimeRegularity_localGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (B : Set (GKEK.Phase d))
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (hLip : LocallyLipschitz U) (hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn D (Function.uncurry u) G := by
  let G₀ : ℝ → GKEK.Phase d → GKEK.Pos d := Classical.choose hu.grad
  let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ z.1 z.2
  have hgrad := Classical.choose_spec hu.grad
  have hGlocal := penaltyLimitPositiveTimeRegularity_gradientLocallyMemLp
    U γ ε k B u hu hLip hε D hDpos
  have huLocal := penaltyLimitPositiveTimeRegularity_valueLocallyMemLp
    U γ ε k B u hu D hDpos
  have hFrozen : ∀ ψ, GKEK.IsTest ψ → tsupport ψ ⊆ D →
      ∫ z, Function.uncurry u z • GKEK.gradP ψ z ∂volume =
        -∫ z, ψ z • G z ∂volume := by
    intro ψ hψ hψD
    have hpositive : tsupport ψ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
      intro z hz
      exact ⟨hDpos (hψD hz) |>.1, Set.mem_univ _⟩
    change ∫ z, u z.1 z.2 • GKEK.gradP ψ z ∂volume =
      -∫ z, ψ z • G₀ z.1 z.2 ∂volume
    exact hgrad.2.2 ψ hψ hpositive
  have hGmeas : AEStronglyMeasurable G (volume.restrict D) := by
    dsimp [G, G₀]
    exact hgrad.1.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  exact ⟨G, penaltyLimitPositiveTimeRegularity_weakGradient D hD
    (Function.uncurry u) G huLocal hGlocal hGmeas hFrozen⟩

private theorem penaltyLimitPositiveTimeRegularity_gibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ (volume : Measure (GKEK.Phase d)) := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply MeasureTheory.withDensity_mono
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact MeasureTheory.withDensity_one

private theorem penaltyLimitPositiveTimeRegularity_sliceSquareBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → GKEK.Phase d → ℝ)
    (k : ℝ) (hk : 0 < k) (hw : GKEK.IsPenalizedSolution U γ ε B k w)
    (t : ℝ) (ht : 0 < t) :
    ∫ x, (w t x) ^ 2 ∂GKEK.gibbs U ε ≤ (GKEK.gibbsTotalMass U ε).toReal := by
  have hd0 : 0 < d := by
    by_contra h
    have hd : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hd : 1 ≤ d := Nat.succ_le_iff.mpr hd0
  have hconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    rcases hU.coercive with ⟨c, hc, C, hC⟩
    refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
    intro q
    calc
      c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C := by
        exact sub_le_sub_left (le_max_left C 0) _
      _ ≤ U q := hC q
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε
      hU.lip hU.nonneg hconf).1
  have henergy := GKEK.Internal.Assembly.penaltyKilledEnergy U qa qb hU γ ε hγ hε
    lam hlevel B hB k t hk ht w hw
  have hgradIntNonneg : 0 ≤
      ∫ s in Set.Icc (0 : ℝ) t,
        ∫ x, ‖Classical.choose hw.grad s x‖ ^ 2 ∂GKEK.gibbs U ε := by
    apply setIntegral_nonneg measurableSet_Icc
    intro s hs
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  have hgradNonneg : 0 ≤ (γ * ε) *
      (∫ s in Set.Icc (0 : ℝ) t,
        ∫ x, ‖Classical.choose hw.grad s x‖ ^ 2 ∂GKEK.gibbs U ε) :=
    mul_nonneg (mul_nonneg hγ.le hε.le) hgradIntNonneg
  have hBmeas := GKEK.Internal.Assembly.penaltyKilledEnergyTerminalMeasurable
    U lam qb B hB
  have hpenIntNonneg : 0 ≤
      ∫ s in Set.Icc (0 : ℝ) t,
        ∫ x in B, (w s x) ^ 2 ∂GKEK.gibbs U ε := by
    apply setIntegral_nonneg measurableSet_Icc
    intro s hs
    exact setIntegral_nonneg hBmeas (fun x hx => sq_nonneg (w s x))
  have hpenNonneg : 0 ≤ k *
      (∫ s in Set.Icc (0 : ℝ) t,
        ∫ x in B, (w s x) ^ 2 ∂GKEK.gibbs U ε) :=
    mul_nonneg hk.le hpenIntNonneg
  have hfirst : (1 / 2 : ℝ) * (∫ x, (w t x) ^ 2 ∂GKEK.gibbs U ε) ≤
      (1 / 2 : ℝ) * ((GKEK.gibbs U ε) Bᶜ).toReal := by
    calc
      (1 / 2 : ℝ) * (∫ x, (w t x) ^ 2 ∂GKEK.gibbs U ε) ≤
          (1 / 2 : ℝ) * (∫ x, (w t x) ^ 2 ∂GKEK.gibbs U ε) +
            (γ * ε) * (∫ s in Set.Icc (0 : ℝ) t,
              ∫ x, ‖Classical.choose hw.grad s x‖ ^ 2 ∂GKEK.gibbs U ε) +
            k * (∫ s in Set.Icc (0 : ℝ) t,
              ∫ x in B, (w s x) ^ 2 ∂GKEK.gibbs U ε) := by
        linarith [hgradNonneg, hpenNonneg]
      _ = (1 / 2 : ℝ) * ((GKEK.gibbs U ε) Bᶜ).toReal := henergy.2
  have hsub : ∫ x, (w t x) ^ 2 ∂GKEK.gibbs U ε ≤
      ((GKEK.gibbs U ε) Bᶜ).toReal := by nlinarith
  have hmeasure : (GKEK.gibbs U ε) Bᶜ ≤ GKEK.gibbsTotalMass U ε := by
    exact measure_mono (Set.subset_univ Bᶜ)
  have hmass' : ((GKEK.gibbs U ε) Bᶜ).toReal ≤
      (GKEK.gibbsTotalMass U ε).toReal :=
    ENNReal.toReal_mono hmass.ne hmeasure
  exact hsub.trans hmass'

set_option linter.style.haveILetI false in
private theorem penaltyLimitPositiveTimeRegularity_localValueLpBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (P : Set (GKEK.Phase d)) (hP : IsCompact P) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ k : {k : ℝ // 0 < k},
      MemLp (Function.uncurry (w ε k.1)) (2 : ℝ≥0∞)
        (volume.restrict (Set.Icc a b ×ˢ P)) ∧
      (eLpNorm (Function.uncurry (w ε k.1)) 2
        (volume.restrict (Set.Icc a b ×ˢ P))).toReal ≤ N := by
  classical
  let I : Set ℝ := Set.Icc a b
  let μt : Measure ℝ := volume.restrict I
  let μg : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let μT : Measure (ℝ × GKEK.Phase d) := μt.prod μg
  let μrect : Measure (ℝ × GKEK.Phase d) := volume.restrict (I ×ˢ P)
  have hI : IsCompact I := isCompact_Icc
  have hIm : MeasurableSet I := hI.measurableSet
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    have hd0 : 0 < d := by
      by_contra h
      have hd : d = 0 := Nat.eq_zero_of_not_pos h
      subst d
      exact hU.ne (Subsingleton.elim _ _)
    have hd : 1 ≤ d := Nat.succ_le_iff.mpr hd0
    have hconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
      rcases hU.coercive with ⟨c, hc, C, hC⟩
      refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
      intro q
      calc
        c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C :=
          sub_le_sub_left (le_max_left C 0) _
        _ ≤ U q := hC q
    exact (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε
      hU.lip hU.nonneg hconf).1
  letI instPositiveTimeRegularityValueGibbsFinite : IsFiniteMeasure μg :=
    ⟨by simpa [μg, GKEK.gibbsTotalMass] using hmass⟩
  letI instPositiveTimeRegularityValueTimeFinite : IsFiniteMeasure μt := by
    dsimp [μt, I]
    infer_instance
  letI instPositiveTimeRegularityValueProductFinite : IsFiniteMeasure μT := inferInstance
  obtain ⟨m, hm, hρ⟩ :=
    penaltyLimitPositiveTimeRegularity_densityLowerOnCompact U ε hε hU.lip P hP
  have hvolLe : volume.restrict P ≤ (ENNReal.ofReal m)⁻¹ • μg.restrict P :=
    penaltyLimitPositiveTimeRegularity_volumeLeGibbsOnCompact U ε m hm P hP hρ
  have hc : (ENNReal.ofReal m)⁻¹ ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hrectEq : μrect = (volume.restrict I).prod (volume.restrict P) := by
    dsimp [μrect, I]
    calc
      volume.restrict (I ×ˢ P) =
          (volume.prod volume).restrict (I ×ˢ P) := by rw [Measure.volume_eq_prod]
      _ = (volume.restrict I).prod (volume.restrict P) :=
        (Measure.prod_restrict I P).symm
  have hvolLe' : volume.restrict P ≤ (ENNReal.ofReal m)⁻¹ • μg := by
    calc
      volume.restrict P ≤ (ENNReal.ofReal m)⁻¹ • μg.restrict P := hvolLe
      _ ≤ (ENNReal.ofReal m)⁻¹ • μg := by
        gcongr
        exact Measure.restrict_le_self
  have hdom : μrect ≤ (ENNReal.ofReal m)⁻¹ • μT := by
    calc
      μrect = μt.prod (volume.restrict P) := by simpa [μt] using hrectEq
      _ ≤ μt.prod ((ENNReal.ofReal m)⁻¹ • μg) :=
        Measure.prod_mono le_rfl hvolLe'
      _ = (ENNReal.ofReal m)⁻¹ • μT := by
        rw [Measure.prod_smul_right]
  have htimeBound (k : {k : ℝ // 0 < k}) :
      ∀ᵐ t ∂μt, ∫ x, (w ε k.1 t x) ^ 2 ∂μg ≤
        (GKEK.gibbsTotalMass U ε).toReal := by
    filter_upwards [ae_restrict_mem hIm] with t ht
    exact penaltyLimitPositiveTimeRegularity_sliceSquareBound U qa qb hU γ ε hγ hε
      lam hlevel B hB (w ε k.1) k.1 k.2 (hw k.1 k.2) t
      (lt_of_lt_of_le ha (Set.mem_Icc.mp ht).1)
  have hmassReal : 0 ≤ (GKEK.gibbsTotalMass U ε).toReal := by positivity
  let V : ℝ := (GKEK.gibbsTotalMass U ε).toReal * (volume I).toReal
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨Real.sqrt (((ENNReal.ofReal m)⁻¹).toReal * V), ?_, ?_⟩
  · positivity
  · intro k
    let f : ℝ × GKEK.Phase d → ℝ := Function.uncurry (w ε k.1)
    let f2 : ℝ × GKEK.Phase d → ℝ := fun z => ‖f z‖ ^ 2
    have hwk := hw k.1 k.2
    obtain ⟨C₀, hC₀⟩ := hwk.bdd
    have hmeas : Measurable f := hwk.meas
    have hboundAE : ∀ᵐ z ∂μT, ‖f z‖ ≤ max C₀ 0 := by
      have htimeAE : ∀ᵐ t ∂μt, t ∈ I := ae_restrict_mem hIm
      have hprodAE : ∀ᵐ z ∂μT, z.1 ∈ I := by
        rw [Measure.ae_prod_iff_ae_ae
          (measurableSet_preimage measurable_fst hIm)]
        filter_upwards [htimeAE] with t ht
        exact Filter.Eventually.of_forall (fun _ => ht)
      filter_upwards [hprodAE] with z hz
      have hzI : z.1 ∈ I := hz
      have htpos : 0 ≤ z.1 := le_trans ha.le (Set.mem_Icc.mp hzI).1
      have ht := hC₀ z.1 htpos z.2
      rw [Real.norm_eq_abs]
      exact le_trans ht (le_max_left C₀ 0)
    have hweightedMem : MemLp f (2 : ℝ≥0∞) μT := by
      apply MemLp.of_bound hmeas.aestronglyMeasurable (max C₀ 0) hboundAE
    have hweightedSq : Integrable f2 μT := by
      simpa [f2] using
        (memLp_two_iff_integrable_sq_norm hweightedMem.aestronglyMeasurable).mp hweightedMem
    have htimeInt : Integrable (fun t => ∫ x, (w ε k.1 t x) ^ 2 ∂μg) μt := by
      simpa [f, f2, μT, μt, μg, I] using hweightedSq.integral_prod_left
    have hconstInt : Integrable (fun _ : ℝ => (GKEK.gibbsTotalMass U ε).toReal) μt :=
      integrable_const _
    have htimeAE := htimeBound k
    have hweightedIntegral :
        ∫ z, f2 z ∂μT ≤ V := by
      have htimeBoundIntegral := integral_mono_ae htimeInt hconstInt htimeAE
      have hFubini : ∫ z, f2 z ∂μT =
          ∫ t, ∫ x, (w ε k.1 t x) ^ 2 ∂μg ∂μt := by
        simpa [f, f2, μT, μt, μg, I] using integral_prod f2 hweightedSq
      calc
        ∫ z, f2 z ∂μT =
            ∫ t, ∫ x, (w ε k.1 t x) ^ 2 ∂μg ∂μt := hFubini
        _ ≤ ∫ t, (GKEK.gibbsTotalMass U ε).toReal ∂μt := htimeBoundIntegral
        _ = V := by
          have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
          simp [V, μt, I, hlen, ENNReal.toReal_ofReal hlen]
          ring
    have hrectMem : MemLp f (2 : ℝ≥0∞) μrect :=
      hweightedMem.of_measure_le_smul hc hdom
    have hrectSq : Integrable f2 μrect := by
      simpa [f2] using
        (memLp_two_iff_integrable_sq_norm hrectMem.aestronglyMeasurable).mp hrectMem
    have hrectNonneg : 0 ≤ᵐ[(ENNReal.ofReal m)⁻¹ • μT] f2 :=
      Filter.Eventually.of_forall (fun z => by dsimp [f2]; positivity)
    have hrectIntegral := integral_mono_measure hdom hrectNonneg
      (hweightedSq.smul_measure hc)
    have hscaled : ∫ z, f2 z ∂((ENNReal.ofReal m)⁻¹ • μT) =
        ((ENNReal.ofReal m)⁻¹).toReal * ∫ z, f2 z ∂μT := by
      rw [integral_smul_measure]
      simp
    rw [hscaled] at hrectIntegral
    have hrectFormula : lpNorm f (2 : ℝ≥0∞) μrect =
        Real.sqrt (∫ z, f2 z ∂μrect) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
        hrectMem.aestronglyMeasurable]
      rw [Real.sqrt_eq_rpow]
      congr 1
      all_goals simp [f2]
    have htimeFormula : (eLpNorm f (2 : ℝ≥0∞) μT).toReal =
        Real.sqrt (∫ z, f2 z ∂μT) := by
      change lpNorm f (2 : ℝ≥0∞) μT = _
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
        hweightedMem.aestronglyMeasurable]
      rw [Real.sqrt_eq_rpow]
      congr 1
      all_goals simp [f2]
    refine ⟨hrectMem, ?_⟩
    change lpNorm f (2 : ℝ≥0∞) μrect ≤ _
    rw [hrectFormula]
    calc
      Real.sqrt (∫ z, f2 z ∂μrect) ≤
          Real.sqrt (((ENNReal.ofReal m)⁻¹).toReal * V) :=
        Real.sqrt_le_sqrt (hrectIntegral.trans
          (mul_le_mul_of_nonneg_left hweightedIntegral (by positivity)))

private theorem penaltyLimitPositiveTimeRegularity_rectangleUniformLpBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (P : Set (GKEK.Phase d)) (hP : IsCompact P) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ k : {k : ℝ // 0 < k},
      MemLp (Function.uncurry (w ε k.1)) (2 : ℝ≥0∞)
        (volume.restrict (Set.Icc a b ×ˢ P)) ∧
      (eLpNorm (Function.uncurry (w ε k.1)) 2
        (volume.restrict (Set.Icc a b ×ˢ P))).toReal ≤ N :=
  penaltyLimitPositiveTimeRegularity_localValueLpBound U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw a b ha hab P hP

private theorem penaltyLimitPositiveTimeRegularity_operatorIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q)
    (B : Set (GKEK.Phase d)) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (hLipD : LocallyLipschitzOn (GKEK.Phase.q '' Prod.snd '' D) U) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      Integrable (fun z => u z.1 z.2 *
        (-GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z))
        (volume.prod (GKEK.gibbs U ε)) := by
  intro ψ hψ hψD
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let μ : Measure (ℝ × GKEK.Phase d) := volume.prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × GKEK.Phase d) := volume.prod volume
  let O : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z
  let F : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * O z
  have hK : IsCompact K := hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hdata := GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
    U γ ε hγ hε D hD hLipD .forward ψ hψ hψD
  have hOmeas : Measurable O := by
    simpa [O, GKEK.gibbsAdjointTestOperator,
      GKEK.KineticOperatorDirection.forward] using hdata.1
  have hOsupport : tsupport O ⊆ K := by simpa [O,
    GKEK.gibbsAdjointTestOperator, GKEK.KineticOperatorDirection.forward] using hdata.2.2.1
  obtain ⟨C, hC, hObounds⟩ := hdata.2.2.2.2
  have hObound : ∀ᵐ z ∂ν.restrict K, ‖O z‖ ≤ C := by
    filter_upwards [hObounds] with z hz
    exact hz.1
  have hμle : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl
      (penaltyLimitPositiveTimeRegularity_gibbsLeVolume U ε hε hU0)
  have hKfinite : ν K < ⊤ := by
    change (volume.prod volume) K < ⊤
    rw [← Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact hK.measure_lt_top
  have hμKfinite : μ K < ⊤ := lt_of_le_of_lt (hμle K) hKfinite
  have hOae : ∀ᵐ z ∂(μ.restrict K), ‖O z‖ ≤ C := by
    have hrestrict : μ.restrict K ≤ ν.restrict K := by
      exact Measure.restrict_mono le_rfl hμle
    exact ae_mono hrestrict hObound
  obtain ⟨C₀, hC₀⟩ := hu.bdd
  let C₁ : ℝ := max C₀ 0
  have hFaemeas : AEStronglyMeasurable F μ := by
    have hmeas : AEStronglyMeasurable (Function.uncurry u) μ :=
      hu.meas.aestronglyMeasurable
    have hprod : AEStronglyMeasurable
        (fun z => Function.uncurry u z * O z) μ :=
      hmeas.mul hOmeas.aestronglyMeasurable
    change AEStronglyMeasurable (fun z => u z.1 z.2 * O z) μ
    exact hprod
  have hFbound : ∀ᵐ z ∂(μ.restrict K), ‖F z‖ ≤ C₁ * C := by
    filter_upwards [hOae, ae_restrict_mem hKmeas] with z hzO hzK
    have ht := (hDpos (hψD hzK)).1
    have hUbound : |u z.1 z.2| ≤ C₁ :=
      le_trans (hC₀ z.1 ht.le z.2) (le_max_left C₀ 0)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hUbound hzO (abs_nonneg _) (le_max_right C₀ 0)
  have hFOn : IntegrableOn F K μ :=
    Measure.integrableOn_of_bounded (by simpa using hμKfinite.ne)
      hFaemeas hFbound
  have hFsupport : Function.support F ⊆ K := by
    intro z hz
    have hzO : O z ≠ 0 := by
      intro hz0
      exact (Function.mem_support.mp hz) (by simp [F, hz0])
    exact hOsupport (subset_tsupport O (Function.mem_support.mpr hzO))
  have hFint : Integrable F μ :=
    (integrableOn_iff_integrable_of_support_subset hFsupport).mp hFOn
  simpa [F, O, μ] using hFint

private theorem penaltyLimitPositiveTimeRegularity_globalToLocalWeighted
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (B : Set (GKEK.Phase d)) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (hDext : D ⊆ Set.univ ×ˢ Bᶜ)
    (hInt : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      Integrable (fun z => u z.1 z.2 *
        (-GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z))
        (volume.prod (GKEK.gibbs U ε))) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.GibbsWeightedParabolicTestPairing .forward D U γ ε
        (Function.uncurry u) ψ = 0 := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let ν : Measure (ℝ × GKEK.Phase d) := volume.prod μ
  let P : Set (ℝ × GKEK.Phase d) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hEq (ψ : ℝ × GKEK.Phase d → ℝ)
      (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) (hψD : tsupport ψ ⊆ D) :
      ∀ z, u z.1 z.2 * (-GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z +
        k * B.indicator 1 z.2 * ψ z) =
          u z.1 z.2 * (-GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z) := by
    intro z
    have hψzero : ∀ z, z ∉ D → ψ z = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      exact fun hz' => hz (hψD hz')
    by_cases hBz : z.2 ∈ B
    · have hzD : z ∉ D := by
        intro hz
        exact (hDext hz).2 hBz
      simp [hBz, hψzero z hzD]
    · simp [hBz]
  have hψInitial (ψ : ℝ × GKEK.Phase d → ℝ)
      (hψD : tsupport ψ ⊆ D) (x : GKEK.Phase d) : ψ (0, x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have hzero := hDpos (hψD hz)
    exact (not_lt_of_ge le_rfl) hzero.1
  have hPmeas : MeasurableSet P := measurableSet_Ioi.prod MeasurableSet.univ
  have hDmeas : MeasurableSet D := hD.measurableSet
  intro ψ hψ hψD
  let F : ℝ × GKEK.Phase d → ℝ := fun z =>
    u z.1 z.2 * (-GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z)
  have hFint : Integrable F ν := by
    change Integrable (fun z => u z.1 z.2 *
      (-GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z)) ν
    exact hInt ψ hψ hψD
  have hFsupport : Function.support F ⊆ D := by
    intro z hz
    have hzK : z ∈ tsupport ψ := by
      by_contra hzK
      have hzero : ψ =ᶠ[𝓝 z] (0 : ℝ × GKEK.Phase d → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hzK
      have hdT := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hzero
      have hdTzero : GKEK.dT (0 : ℝ × GKEK.Phase d → ℝ) z = 0 := by simp [GKEK.dT]
      have hadj := penaltyLimitPositiveTimeRegularity_diffCongr ψ 0 z hzero
      have hadjzero : GKEK.adjOp U γ ε (0 : ℝ × GKEK.Phase d → ℝ) z = 0 := by
        simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP, gradient]
      have hadjEq : GKEK.adjOp U γ ε ψ z =
          GKEK.adjOp U γ ε (0 : ℝ × GKEK.Phase d → ℝ) z := by
        unfold GKEK.adjOp
        rw [hadj.2.1, hadj.2.2.1, hadj.2.2.2]
      have : F z = 0 := by
        dsimp [F]
        rw [hdT.1, hadjEq]
        simp [GKEK.dT, hadjzero]
      exact (Function.mem_support.mp hz) this
    exact hψD hzK
  have hFzero : ∀ z, z ∉ P → F z = 0 := by
    intro z hz
    apply Function.notMem_support.mp
    intro hzF
    have hzP : z ∈ P := by
      simpa [P] using hDpos (hFsupport hzF)
    exact hz hzP
  have hFrestrict : ∫ z in P, F z ∂ν = ∫ z, F z ∂ν := by
    rw [← integral_indicator hPmeas]
    congr 1
    funext z
    by_cases hz : z ∈ P
    · simp [hz]
    · simp [hz, hFzero z hz]
  set_option linter.style.haveILetI false in
  letI instPositiveTimeGibbsSF : SFinite μ := by
    dsimp [μ, GKEK.gibbs]
    infer_instance
  have hFintP : Integrable F ((volume.restrict (Set.Ioi 0)).prod μ) := by
    have hmeasure : (volume.restrict (Set.Ioi 0)).prod μ = ν.restrict P := by
      dsimp [ν, P]
      rw [Measure.restrict_prod_eq_prod_univ]
    rw [hmeasure]
    exact hFint.mono_measure Measure.restrict_le_self
  have hFprod :
      ∫ z, F z ∂((volume.restrict (Set.Ioi 0)).prod μ) =
        ∫ t in Set.Ioi 0, ∫ x, F (t, x) ∂μ ∂volume := by
    simpa only [Function.uncurry] using
      (MeasureTheory.integral_prod (μ := volume.restrict (Set.Ioi 0)) (ν := μ)
        F hFintP)
  have hweak := hu.weak ψ hψ
  have hiterated : ∫ t in Set.Ioi 0, ∫ x, F (t, x) ∂μ ∂volume = 0 := by
    have hleft : ∫ t in Set.Ioi 0, ∫ x,
        u t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
          k * B.indicator 1 x * ψ (t, x)) ∂μ ∂volume =
          ∫ t in Set.Ioi 0, ∫ x, F (t, x) ∂μ ∂volume := by
      congr 1
      funext t
      apply integral_congr_ae
      filter_upwards with x
      exact hEq ψ hψ hψD (t, x)
    have hright : ∫ x, (Bᶜ).indicator 1 x * ψ (0, x) ∂μ = 0 := by
      have hfun : (fun x => (Bᶜ).indicator 1 x * ψ (0, x)) = 0 := by
        funext x
        rw [hψInitial ψ hψD x]
        simp
      rw [hfun]
      simp
    calc
      ∫ t in Set.Ioi 0, ∫ x, F (t, x) ∂μ =
          ∫ t in Set.Ioi 0, ∫ x,
            u t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
              k * B.indicator 1 x * ψ (t, x)) ∂μ := hleft.symm
      _ = ∫ x, (Bᶜ).indicator 1 x * ψ (0, x) ∂μ := hweak
      _ = 0 := hright
  have hproduct : ∫ z, F z ∂ν = 0 := by
    calc
      ∫ z, F z ∂ν = ∫ z in P, F z ∂ν := hFrestrict.symm
      _ = ∫ z, F z ∂((volume.restrict (Set.Ioi 0)).prod μ) := by
        rw [show (volume.restrict (Set.Ioi 0)).prod μ = ν.restrict P from by
          dsimp [ν, P]
          rw [Measure.restrict_prod_eq_prod_univ]]
      _ = ∫ t in Set.Ioi 0, ∫ x, F (t, x) ∂μ ∂volume := hFprod
      _ = 0 := hiterated
  have hlocal : ∫ z in D, F z ∂ν = ∫ z, F z ∂ν := by
    rw [← integral_indicator hDmeas]
    congr 1
    funext z
    by_cases hz : z ∈ D
    · simp [hz]
    · have hFz : F z = 0 := by
        by_contra hne
        have hzK : z ∈ Function.support F := Function.mem_support.mpr hne
        exact hz (hFsupport hzK)
      simp [hz, hFz]
  change ∫ z in D, F z ∂ν = 0
  rw [hlocal, hproduct]

private theorem penaltyLimitPositiveTimeRegularity_weightedToOrdinary {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' Prod.snd '' D) U)
    (u : ℝ × GKEK.Phase d → ℝ)
    (hu : LocallyIntegrableOn u D (volume.prod volume))
    (hEq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D →
      GKEK.GibbsWeightedParabolicTestPairing .forward D U γ ε u φ = 0) :
    ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u φ = 0 := by
  classical
  let σzero : GKEK.SignedRadonMeasureOn D :=
    ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
      Measure.MutuallySingular.zero_left⟩
  have hweighted : GKEK.GibbsWeightedParabolicDistributionEquationOn
      .forward D U γ ε u σzero := by
    refine ⟨hD, hu, ?_⟩
    intro φ hφ hφD
    rw [hEq φ hφ hφD]
    simp [σzero, GKEK.signedRadonPairing]
  have hordinary :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).2.1
      .forward D hD hLip u hu σzero |>.1.mp hweighted
  intro φ hφ hφD
  have hpair := hordinary.2.2 φ hφ hφD
  simpa [GKEK.OrdinaryParabolicSourcePairing, GKEK.signedRadonPairing,
    σzero] using hpair

private theorem penaltyLimitPositiveTimeRegularity_fluxReflection {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × GKEK.Phase d → ℝ)
    (hu : LocallyIntegrableOn u D (volume.prod volume))
    (hs : LocallyIntegrableOn s D (volume.prod volume))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (hEq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u φ =
        ∫ z in D, s z * φ z ∂(volume.prod volume)) :
    let Rq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
      fun z => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)
    GKEK.KineticLocalWeakEquation (Rq '' D) γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => s (Rq z)) (fun z => u (Rq z)) (fun z => G (Rq z)) := by
  classical
  let Rq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    fun z => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)
  have hphaseCD : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      GKEK.Phase.mk (-x.q) x.p) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      WithLp.toLp 2 (-((WithLp.ofLp x).1), (WithLp.ofLp x).2))
    exact WithLp.contDiff_toLp (n := ∞) |>.comp
      (((contDiff_fst (𝕜 := ℝ) (E := GKEK.Pos d) (F := GKEK.Pos d)
          (n := ∞)).neg.prodMk
        (contDiff_snd (𝕜 := ℝ) (E := GKEK.Pos d) (F := GKEK.Pos d)
          (n := ∞))).comp
        (WithLp.contDiff_ofLp (𝕜 := ℝ) (E := GKEK.Pos d)
          (F := GKEK.Pos d) (p := (2 : ℝ≥0∞)) (n := ∞)))
  have hphaseCont : Continuous (fun x : GKEK.Phase d =>
      GKEK.Phase.mk (-x.q) x.p) := hphaseCD.continuous
  have hRcont : Continuous Rq := continuous_fst.prodMk
    (hphaseCont.comp continuous_snd)
  have hRcd : ContDiff ℝ ∞ Rq := contDiff_fst.prodMk
    (hphaseCD.comp contDiff_snd)
  have hRinv : ∀ z, Rq (Rq z) = z := by
    intro z
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective
      simp only [Rq, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_toLp, neg_neg]
  let e : (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
    Homeomorph.mk ⟨Rq, Rq, hRinv, hRinv⟩ hRcont hRcont
  have htest (ψ : ℝ × GKEK.Phase d → ℝ)
      (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
      GKEK.IsSmoothCompactTimePhaseTest (fun z => ψ (Rq z)) := by
    constructor
    · exact hψ.1.comp hRcd
    · exact hψ.2.comp_homeomorph e
  have hsupport (ψ : ℝ × GKEK.Phase d → ℝ)
      (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
      (hψD : tsupport ψ ⊆ Rq '' D) :
      tsupport (fun z => ψ (Rq z)) ⊆ D := by
    rw [show (fun z => ψ (Rq z)) = ψ ∘ e by rfl,
      tsupport_comp_eq_preimage ψ e]
    intro z hz
    have hz' : Rq z ∈ Rq '' D := hψD hz
    rcases hz' with ⟨y, hy, hRy⟩
    have : y = z := by
      simpa only [hRinv] using congrArg Rq hRy
    simpa [this] using hy
  have hEqR : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Rq '' D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u
        (fun z => ψ (Rq z)) =
        ∫ z in D, s z * ψ (Rq z) ∂(volume.prod volume) := by
    intro ψ hψ hψD
    exact hEq (fun z => ψ (Rq z)) (htest ψ hψ) (hsupport ψ hψ hψD)
  have hoperator :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
      U γ ε hγ hε
  exact (hoperator.2.2.2.2.2.1 D hD hLip u s G hu hs hG).1.mp hEqR

private theorem penaltyLimitPositiveTimeRegularity_exteriorFluxEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q)
    (B : Set (GKEK.Phase d)) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u)
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (hDext : D ⊆ Set.univ ×ˢ Bᶜ)
    (hLip : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D (Function.uncurry u) G) :
    let Rq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
      fun z => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)
    GKEK.KineticLocalWeakEquation (Rq '' D) γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun _ => 0) (fun z => u (Rq z).1 (Rq z).2) (fun z => G (Rq z)) := by
  classical
  have hInt := penaltyLimitPositiveTimeRegularity_operatorIntegrable
    U γ ε k hγ hε hU0 B u hu D hD hDpos hLip
  have hweighted := penaltyLimitPositiveTimeRegularity_globalToLocalWeighted
    U γ ε k B u hu D hD hDpos hDext hInt
  have huLoc := penaltyLimitPositiveTimeRegularity_locallyIntegrable
    U γ ε k B u hu D hD hDpos
  have hordinary := penaltyLimitPositiveTimeRegularity_weightedToOrdinary
    U γ ε hγ hε D hD hLip (Function.uncurry u) huLoc hweighted
  have hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε
        (Function.uncurry u) ψ = ∫ z in D, (0 : ℝ) * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψD
    rw [hordinary ψ hψ hψD]
    simp
  have hzero : LocallyIntegrableOn (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) D
      (volume.prod volume) := by
    intro t hx
    exact integrableAtFilter_zero
  exact penaltyLimitPositiveTimeRegularity_fluxReflection U γ ε hγ hε D hD hLip
    (Function.uncurry u) 0 huLoc hzero G hG hEq

private theorem penaltyLimitPositiveTimeRegularity_terminalClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : IsClosed B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq')
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hq').pow 2 |>.add ((continuous_norm.comp hp').pow 2)
  apply isClosed_le
  · exact hsum
  · exact continuous_const

private theorem penaltyLimitPositiveTimeRegularity_actualExteriorFluxEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (k : ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      let D : Set (ℝ × GKEK.Phase d) := Set.Ioi 0 ×ˢ Bᶜ
      let Rq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
        fun z => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)
      GKEK.KineticLocalWeakEquation (Rq '' D) γ ε
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)
        (fun _ => 0) (fun z => u (Rq z).1 (Rq z).2) (fun z => G (Rq z)) := by
  have hBclosed := penaltyLimitPositiveTimeRegularity_terminalClosed U lam qb B hB
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi 0 ×ˢ Bᶜ
  have hD : IsOpen D := isOpen_Ioi.prod hBclosed.isOpen_compl
  have hDpos : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    intro z hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hDext : D ⊆ Set.univ ×ˢ Bᶜ := by
    intro z hz
    exact ⟨Set.mem_univ _, hz.2⟩
  have hLip : LocallyLipschitzOn (GKEK.Phase.q '' Prod.snd '' D) U := by
    intro q hq
    rcases hU.lip q with ⟨C, t, ht, hCt⟩
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hCt⟩
  obtain ⟨G, hG⟩ := penaltyLimitPositiveTimeRegularity_localGradient
    U γ ε k B u hu hU.lip hε D hD hDpos
  refine ⟨G, ?_⟩
  dsimp [D]
  exact penaltyLimitPositiveTimeRegularity_exteriorFluxEquation U γ ε k hγ hε
    hU.nonneg B u hu (Set.Ioi 0 ×ˢ Bᶜ) hD hDpos hDext hLip G hG

private theorem penaltyLimitPositiveTimeRegularity_uniformCompactHolderFromLocal
    {X ι : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (α C : ℝ) (hα : 0 < α) (hC : 0 < C)
    (V : K → Set X) (hVopen : ∀ x, IsOpen (V x))
    (hVself : ∀ x : K, (x : X) ∈ V x)
    (f : ι → X → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ i y, y ∈ K → |f i y| ≤ M)
    (hlocal : ∀ i (x : K) y y', y ∈ K → y' ∈ K →
      y ∈ V x → y' ∈ V x → |f i y - f i y'| ≤ C * dist y y' ^ α) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i y y', y ∈ K → y' ∈ K →
      |f i y - f i y'| ≤ C' * dist y y' ^ α := by
  classical
  by_cases hKn : K.Nonempty
  · obtain ⟨coverFin, hcover⟩ := hK.elim_finite_subcover V hVopen (by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hVself ⟨y, hy⟩⟩)
    have hWopen (i : {x : K // x ∈ coverFin}) : IsOpen (V i.1) := hVopen i.1
    have hWcover : K ⊆ ⋃ i : {x : K // x ∈ coverFin}, V i.1 := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hcover hy)
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxy⟩
    obtain ⟨δ₀, hδ₀, hδcover₀⟩ := lebesgue_number_lemma_of_metric hK hWopen hWcover
    let δ : ℝ := min δ₀ 1
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    have hδcover : ∀ y ∈ K, ∃ i : {x : K // x ∈ coverFin}, Metric.ball y δ ⊆ V i.1 := by
      intro y hy
      obtain ⟨i, hi⟩ := hδcover₀ y hy
      refine ⟨i, ?_⟩
      intro z hz
      apply hi
      have hz' : dist z y < δ := by simpa [Metric.mem_ball] using hz
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hz' (min_le_left δ₀ 1))
    let Ffar : ℝ := 2 * M / δ ^ α
    have hδpow : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
    refine ⟨max C Ffar, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    intro i y y' hy hy'
    by_cases hclose : dist y y' < δ
    · obtain ⟨x, hx⟩ := hδcover y hy
      have hyV : y ∈ V x := hx (by simpa [Metric.mem_ball] using hδ)
      have hy'V : y' ∈ V x := hx (by simpa [Metric.mem_ball, dist_comm] using hclose)
      exact (hlocal i x y y' hy hy' hyV hy'V).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (dist_nonneg) _))
    · have hdist : δ ≤ dist y y' := le_of_not_gt hclose
      have hpow : δ ^ α ≤ dist y y' ^ α := Real.rpow_le_rpow hδ.le hdist hα.le
      have hdiff : |f i y - f i y'| ≤ 2 * M := by
        calc
          |f i y - f i y'| ≤ |f i y| + |f i y'| := abs_sub _ _
          _ ≤ M + M := add_le_add (hbound i y hy) (hbound i y' hy')
          _ = 2 * M := by ring
      have hscaled : Ffar * δ ^ α = 2 * M := by
        dsimp [Ffar]
        field_simp
      calc
        |f i y - f i y'| ≤ 2 * M := hdiff
        _ = Ffar * δ ^ α := hscaled.symm
        _ ≤ Ffar * dist y y' ^ α := mul_le_mul_of_nonneg_left hpow
          (div_nonneg (mul_nonneg (by norm_num) hM) hδpow.le)
        _ ≤ max C Ffar * dist y y' ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (dist_nonneg) _)
  · refine ⟨C, hC, ?_⟩
    intro i y y' hy hy'
    exact False.elim (hKn ⟨y, hy⟩)

private noncomputable def penaltyLimitPositiveTimeRegularity_phaseReflectionIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.neg ℝ) (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem penaltyLimitPositiveTimeRegularity_phaseReflectionIso_apply {d : ℕ}
    (x : GKEK.Phase d) :
    penaltyLimitPositiveTimeRegularity_phaseReflectionIso d x =
      GKEK.Phase.mk (-x.q) x.p := by
  unfold penaltyLimitPositiveTimeRegularity_phaseReflectionIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem penaltyLimitPositiveTimeRegularity_phaseReflectionMeasurePreserving
    (d : ℕ) :
    MeasurePreserving (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p)
      volume volume := by
  have h := LinearIsometryEquiv.measurePreserving
    (penaltyLimitPositiveTimeRegularity_phaseReflectionIso d)
  convert h using 1
  exact funext penaltyLimitPositiveTimeRegularity_phaseReflectionIso_apply

private theorem penaltyLimitPositiveTimeRegularity_spacetimeReflectionMeasurePreserving
    {d : ℕ} :
    MeasurePreserving
      (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p))
      volume volume := by
  have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (penaltyLimitPositiveTimeRegularity_phaseReflectionMeasurePreserving d)
  change MeasurePreserving
    (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p))
      (volume.prod volume) (volume.prod volume)
  exact hprod

private theorem penaltyLimitPositiveTimeRegularity_continuousEqOnOpen
    {d : ℕ} {O : Set (ℝ × GKEK.Phase d)}
    (hO : IsOpen O) (f g : ℝ × GKEK.Phase d → ℝ)
    (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hEq : f =ᵐ[volume.restrict O] g) : Set.EqOn f g O :=
  Measure.eqOn_open_of_ae_eq hEq hO hf hg

private theorem penaltyLimitPositiveTimeRegularity_phaseNormBound {d : ℕ}
    (x : GKEK.Phase d) : ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hrepr : x = GKEK.Phase.mk x.q x.p := by
    apply WithLp.ofLp_injective
    rfl
  rw [hrepr, GKEK.Phase.mk]
  rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hq : 0 ≤ ‖x.q‖ := norm_nonneg _
  have hp : 0 ≤ ‖x.p‖ := norm_nonneg _
  simp only [GKEK.Phase.q, GKEK.Phase.p, WithLp.toLp_fst,
    WithLp.toLp_snd, ENNReal.toReal_ofNat]
  have hbase : ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 ≤ (‖x.q‖ + ‖x.p‖) ^ 2 := by
    nlinarith [sq_nonneg (‖x.q‖ - ‖x.p‖)]
  have hpow := Real.rpow_le_rpow (by positivity) hbase (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hrhs : ((‖x.q‖ + ‖x.p‖) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) =
      ‖x.q‖ + ‖x.p‖ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_sq (add_nonneg hq hp)
  simpa [GKEK.Phase.q, GKEK.Phase.p] using hpow.trans_eq hrhs

private theorem penaltyLimitPositiveTimeRegularity_cylinderDistBound {d : ℕ}
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (z₀ z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    dist z z₀ ≤ (3 + ‖z₀.2.p‖) * r := by
  change z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < r at hz
  rcases hz with ⟨htlo, hthi, hq, hp⟩
  have hdt : |z.1 - z₀.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hqdiff : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    have hdecomp : z.2.q - z₀.2.q =
        (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
          (z.1 - z₀.1) • z₀.2.p := by module
    rw [hdecomp]
    calc
      _ ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
          ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hq.le (mul_le_mul_of_nonneg_right hdt (norm_nonneg _))
  have hpDiff : ‖z.2.p - z₀.2.p‖ ≤ r := hp.le
  have hphase : ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by
    calc
      ‖z.2 - z₀.2‖ ≤ ‖(z.2 - z₀.2).q‖ + ‖(z.2 - z₀.2).p‖ :=
        penaltyLimitPositiveTimeRegularity_phaseNormBound _
      _ = ‖z.2.q - z₀.2.q‖ + ‖z.2.p - z₀.2.p‖ := by simp [GKEK.Phase.q, GKEK.Phase.p]
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := add_le_add hqdiff hpDiff
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  apply max_le
  · have hr2 : r ^ 2 ≤ r := by nlinarith
    calc
      |z.1 - z₀.1| ≤ r ^ 2 := hdt
      _ ≤ r := hr2
      _ ≤ (3 + ‖z₀.2.p‖) * r := by nlinarith [mul_nonneg (norm_nonneg z₀.2.p) hr.le]
  · have hr2 : r ^ 2 ≤ r := by nlinarith
    have hr3 : r ^ 3 ≤ r := by nlinarith
    have hr2p : r ^ 2 * ‖z₀.2.p‖ ≤ r * ‖z₀.2.p‖ :=
      mul_le_mul_of_nonneg_right hr2 (norm_nonneg _)
    calc
      ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := hphase
      _ ≤ r + r * ‖z₀.2.p‖ + r := by nlinarith [hr3, hr2p]
      _ ≤ (3 + ‖z₀.2.p‖) * r := by ring_nf; nlinarith

private theorem penaltyLimitPositiveTimeRegularity_existsPatchCylinder {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (x : ℝ × GKEK.Phase d) (hx : x ∈ D) (ht : 0 < x.1) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ r ^ 2 < x.1 / 2 ∧
      let c : ℝ × GKEK.Phase d :=
        (x.1 + r ^ 2 / 8, GKEK.Phase.mk (x.2.q + (r ^ 2 / 8) • x.2.p) x.2.p)
      IsCompact (closure (GKEK.kineticCylinder r hr c)) ∧
      closure (GKEK.kineticCylinder r hr c) ⊆ D ∧
      x ∈ GKEK.kineticOpenCylinder (r / 2) (by positivity) c := by
  rcases Metric.isOpen_iff.mp hD x hx with ⟨δ, hδ, hball⟩
  let P : ℝ := ‖x.2.p‖
  let r : ℝ := min (1 / 2) (min (Real.sqrt (x.1 / 2) / 2)
    (δ / (4 * (4 + 2 * P))))
  have hP : 0 ≤ P := norm_nonneg _
  have hden : 0 < 4 * (4 + 2 * P) := by positivity
  have hhalf : 0 < x.1 / 2 := by linarith
  have hsqrt : 0 < Real.sqrt (x.1 / 2) := Real.sqrt_pos.2 hhalf
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by norm_num) (lt_min (by positivity) (div_pos hδ hden))
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (min_le_left _ _).trans (by norm_num)
  have hrt : r ^ 2 < x.1 / 2 := by
    have hrsmall : r ≤ Real.sqrt (x.1 / 2) / 2 := by
      dsimp [r]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hsqrtSq : (Real.sqrt (x.1 / 2)) ^ 2 = x.1 / 2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (Real.sqrt (x.1 / 2) / 2)]
  have hrad : (4 + 2 * P) * r ≤ δ / 4 := by
    have hrsmall : r ≤ δ / (4 * (4 + 2 * P)) := by
      dsimp [r]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hrsmall (le_of_lt hden)
    have hcancel : (4 + 2 * P) * (δ / (4 * (4 + 2 * P))) = δ / 4 := by
      field_simp
    nlinarith
  let c : ℝ × GKEK.Phase d :=
    (x.1 + r ^ 2 / 8, GKEK.Phase.mk (x.2.q + (r ^ 2 / 8) • x.2.p) x.2.p)
  have hcenter : dist c x ≤ (1 + P) * r := by
    rw [Prod.dist_eq, Real.dist_eq]
    have htime : |c.1 - x.1| ≤ r := by
      dsimp [c]
      have hr2 : r ^ 2 ≤ r := by nlinarith
      have hsub : x.1 + r ^ 2 / 8 - x.1 = r ^ 2 / 8 := by ring
      rw [hsub]
      rw [abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 8)]
      nlinarith
    have hphase : dist c.2 x.2 ≤ P * r := by
      have hnorm := penaltyLimitPositiveTimeRegularity_phaseNormBound (c.2 - x.2)
      have hdelta : 0 ≤ r ^ 2 / 8 := by positivity
      have hq : (c.2 - x.2).q = (r ^ 2 / 8) • x.2.p := by
        simp [c, GKEK.Phase.q, GKEK.Phase.mk]
      have hp : (c.2 - x.2).p = 0 := by simp [c, GKEK.Phase.p, GKEK.Phase.mk]
      rw [dist_eq_norm]
      calc
        ‖c.2 - x.2‖ ≤ ‖(c.2 - x.2).q‖ + ‖(c.2 - x.2).p‖ := hnorm
        _ = (r ^ 2 / 8) * P := by
          rw [hq, hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdelta]
          simp [P]
        _ ≤ P * r := by
          have hr2 : r ^ 2 ≤ r := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hr2 hP]
    calc
      max (|c.1 - x.1|) (dist c.2 x.2) ≤ max r (P * r) :=
        max_le (htime.trans (le_max_left _ _)) (hphase.trans (le_max_right _ _))
      _ ≤ (1 + P) * r := by
        have hPmul : P * r ≤ (1 + P) * r := by nlinarith [mul_nonneg hP hr.le]
        have hrmul : r ≤ (1 + P) * r := by nlinarith [mul_nonneg hP hr.le]
        exact max_le hrmul hPmul
  have hQball : GKEK.kineticCylinder r hr c ⊆ Metric.closedBall x (δ / 2) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hzc : dist z c ≤ (3 + ‖c.2.p‖) * r :=
      penaltyLimitPositiveTimeRegularity_cylinderDistBound r hr hr1 c z hz
    have hcp : ‖c.2.p‖ = P := by dsimp [c, P]; rfl
    have hsum : dist z x ≤ dist z c + dist c x := dist_triangle z c x
    have hzc' : dist z c ≤ (3 + P) * r := by simpa [hcp] using hzc
    have hbound : dist z c + dist c x ≤ (4 + 2 * P) * r := by
      calc
        dist z c + dist c x ≤ (3 + P) * r + (1 + P) * r := add_le_add hzc' hcenter
        _ = (4 + 2 * P) * r := by ring
    have hfinal : dist z x ≤ δ / 4 := hsum.trans hbound |>.trans hrad
    exact hfinal.trans (by linarith)
  have hclosedBallCompact : IsCompact (Metric.closedBall x (δ / 2)) :=
    isCompact_closedBall x (δ / 2)
  have hclosure : closure (GKEK.kineticCylinder r hr c) ⊆ Metric.closedBall x (δ / 2) :=
    closure_minimal hQball hclosedBallCompact.isClosed
  have hcompact : IsCompact (closure (GKEK.kineticCylinder r hr c)) :=
    hclosedBallCompact.of_isClosed_subset isClosed_closure hclosure
  have hclosedBall : Metric.closedBall x (δ / 2) ⊆ Metric.ball x δ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hcloseD : closure (GKEK.kineticCylinder r hr c) ⊆ D :=
    hclosure.trans (hclosedBall.trans hball)
  have hxinner : x ∈ GKEK.kineticOpenCylinder (r / 2) (by positivity) c := by
    change c.1 - (r / 2) ^ 2 < x.1 ∧ x.1 < c.1 ∧
      ‖x.2.q - c.2.q - (x.1 - c.1) • c.2.p‖ < (r / 2) ^ 3 ∧
        ‖x.2.p - c.2.p‖ < r / 2
    dsimp [c]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [sq_nonneg r]
    · have hpos : 0 < r ^ 2 / 8 := by positivity
      nlinarith
    · have hqzero : x.2.q -
          (x.2.q + (r ^ 2 / 8) • x.2.p) -
            (x.1 - (x.1 + r ^ 2 / 8)) • x.2.p = 0 := by module
      have hcq :
          (GKEK.Phase.mk (x.2.q + (r ^ 2 / 8) • x.2.p) x.2.p).q =
            x.2.q + (r ^ 2 / 8) • x.2.p := by
        simp [GKEK.Phase.q, GKEK.Phase.mk]
      have hcp :
          (GKEK.Phase.mk (x.2.q + (r ^ 2 / 8) • x.2.p) x.2.p).p = x.2.p := by
        simp [GKEK.Phase.p, GKEK.Phase.mk]
      rw [hcq, hcp, hqzero, norm_zero]
      positivity
    · simp only [GKEK.Phase.p, GKEK.Phase.mk, sub_self, norm_zero]
      positivity
  refine ⟨r, hr, hr1, hrt, ?_, hcloseD, hxinner⟩
  simpa [c] using hcompact

private theorem penaltyLimitPositiveTimeRegularity_openCylinderSubsetClosed {d : ℕ}
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  intro z hz
  change z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r at hz
  change z₀.1 - R ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < R
  rcases hz with ⟨htlo, hthi, hq, hp⟩
  have hsq : r ^ 2 ≤ R ^ 2 := by nlinarith
  have hcube : r ^ 3 ≤ R ^ 3 := by
    have hRr : 0 ≤ R - r := sub_nonneg.mpr hrR
    have hpoly : 0 ≤ R ^ 2 + R * r + r ^ 2 := by positivity
    nlinarith [mul_nonneg hRr hpoly]
  exact ⟨lt_of_le_of_lt (by linarith : z₀.1 - R ^ 2 ≤ z₀.1 - r ^ 2) htlo, hthi.le,
    lt_of_lt_of_le hq hcube,
    lt_of_lt_of_le hp hrR⟩

private theorem penaltyLimitPositiveTimeRegularity_compactPatchDriftBound {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (U : GKEK.Pos d → ℝ)
    (γ : ℝ) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' Prod.snd '' D) U)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆
      (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) '' D) :
    GKEK.EssentiallyBoundedVectorOn volume K
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) :=
  (GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
    D hD U γ hLip).1 K hK hKD

-- The composed local flux and measure transfers exceed the default heartbeat budget; keep this
-- leaf bounded at 400000 heartbeats while preserving the full local estimate.
set_option maxHeartbeats 400000 in -- Local flux transfer and measure pullback exceed the default budget.
private theorem penaltyLimitPositiveTimeRegularity_patchHolder
    {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (x : ℝ × GKEK.Phase d) (hx : x ∈
      (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) ''
        (Set.Ioi (0 : ℝ) ×ˢ Bᶜ)) :
    ∃ α C M : ℝ, ∃ V : Set (ℝ × GKEK.Phase d),
      0 < α ∧ α < 1 ∧ 0 < C ∧ 0 ≤ M ∧ IsOpen V ∧ x ∈ V ∧
      (∀ k : {k : ℝ // 0 < k}, ∀ z, z ∈ V →
        |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)| ≤ M) ∧
      (∀ k : {k : ℝ // 0 < k}, ∀ z z', z ∈ V → z' ∈ V →
        |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) -
          w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p)| ≤ C * dist z z' ^ α) := by
  classical
  let R : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi 0 ×ˢ Bᶜ
  let D' : Set (ℝ × GKEK.Phase d) := R '' D
  have hRinv : ∀ z, R (R z) = z := by
    intro z
    apply Prod.ext
    · rfl
    · change GKEK.Phase.mk (- (GKEK.Phase.mk (-z.2.q) z.2.p).q)
        (GKEK.Phase.mk (-z.2.q) z.2.p).p = z.2
      have hq : (GKEK.Phase.mk (-z.2.q) z.2.p).q = -z.2.q := by
        simp [GKEK.Phase.q, GKEK.Phase.mk]
      have hp : (GKEK.Phase.mk (-z.2.q) z.2.p).p = z.2.p := by
        simp [GKEK.Phase.p, GKEK.Phase.mk]
      rw [hq, hp, neg_neg]
      apply WithLp.ofLp_injective
      rfl
  have hRpres : MeasurePreserving R volume volume := by
    simpa [R] using penaltyLimitPositiveTimeRegularity_spacetimeReflectionMeasurePreserving
      (d := d)
  have hRmeas : Measurable R := hRpres.measurable
  have hRemb : MeasurableEmbedding R :=
    (MeasurableEquiv.ofInvolutive R hRinv hRmeas).measurableEmbedding
  have hRcont : Continuous R := by
    have hp : Continuous (fun y : GKEK.Phase d =>
        GKEK.Phase.mk (-y.q) y.p) :=
      (penaltyLimitPositiveTimeRegularity_phaseReflectionIso d).continuous
    exact continuous_fst.prodMk (hp.comp continuous_snd)
  have hDclosed : IsClosed B := penaltyLimitPositiveTimeRegularity_terminalClosed U lam qb B hB
  have hDopen : IsOpen D := isOpen_Ioi.prod hDclosed.isOpen_compl
  have hD'image : D' = R ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨y, hy, hzy⟩
      have hyEq : y = R z := by
        have h := congrArg R hzy
        simpa only [hRinv] using h
      simpa [hyEq] using hy
    · intro hz
      exact ⟨R z, hz, hRinv z⟩
  have hD'open : IsOpen D' := by rw [hD'image]; exact hDopen.preimage hRcont
  have hxD' : x ∈ D' := hx
  have htx : 0 < x.1 := by
    rcases hx with ⟨y, hy, hxy⟩
    have htime : y.1 = x.1 := by simpa [R] using congrArg Prod.fst hxy
    simpa [htime] using hy.1
  obtain ⟨r, hr, hr1, hrt, hccompact, hcD, hxinner⟩ :=
    penaltyLimitPositiveTimeRegularity_existsPatchCylinder hD'open x hxD' htx
  let c : ℝ × GKEK.Phase d :=
    (x.1 + r ^ 2 / 8, GKEK.Phase.mk (x.2.q + (r ^ 2 / 8) • x.2.p) x.2.p)
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr c
  let Qbar : Set (ℝ × GKEK.Phase d) := closure Q
  let r₁ : ℝ := r / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁r : r₁ < r := by dsimp [r₁]; linarith
  have hOopen : IsOpen (GKEK.kineticOpenCylinder r hr c) :=
    penaltyLimitPositiveTimeRegularity_openCylinder r hr c
  have hVopen : IsOpen (GKEK.kineticOpenCylinder r₁ hr₁ c) :=
    penaltyLimitPositiveTimeRegularity_openCylinder r₁ hr₁ c
  let V : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r₁ hr₁ c
  have hVClosed : V ⊆ GKEK.kineticCylinder r₁ hr₁ c :=
    penaltyLimitPositiveTimeRegularity_openCylinderSubsetClosed hr₁ hr₁ le_rfl c
  have hVQ : V ⊆ Q :=
    penaltyLimitPositiveTimeRegularity_openCylinderSubsetClosed hr₁ hr hr₁r.le c
  have hOQ : GKEK.kineticOpenCylinder r hr c ⊆ Q :=
    penaltyLimitPositiveTimeRegularity_openCylinderSubsetClosed hr hr le_rfl c
  have hOsub : GKEK.kineticOpenCylinder r hr c ⊆ D' :=
    hOQ.trans (subset_closure.trans hcD)
  have hVsub : V ⊆ D' := hVQ.trans (subset_closure.trans hcD)
  have hD'pos : D' ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨hy.1, Set.mem_univ _⟩
  have hLip : LocallyLipschitzOn (GKEK.Phase.q '' Prod.snd '' D) U := by
    intro q hq
    rcases hU.lip q with ⟨C, t, ht, hCt⟩
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hCt⟩
  have ha : 0 < c.1 - r ^ 2 := by
    change 0 < x.1 + r ^ 2 / 8 - r ^ 2 at *
    nlinarith [hrt]
  let a : ℝ := c.1 - r ^ 2
  let b : ℝ := c.1
  have htimeRect : Q ⊆ Set.Icc a b ×ˢ Set.univ := by
    intro z hz
    change c.1 - r ^ 2 < z.1 ∧ z.1 ≤ c.1 ∧ _ ∧ _ at hz
    exact ⟨⟨hz.1.le, hz.2.1⟩, Set.mem_univ _⟩
  have hRcontinuous : Continuous (fun z : ℝ × GKEK.Phase d => R z) := hRcont
  have hPcompact : IsCompact (Prod.snd '' (R '' Qbar)) := by
    have himage : Prod.snd '' (R '' Qbar) = (fun z => (R z).2) '' Qbar := by
      ext p
      constructor
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨R y, ⟨y, hy, rfl⟩, rfl⟩
    rw [himage]
    exact hccompact.image (continuous_snd.comp hRcontinuous)
  let P : Set (GKEK.Phase d) := Prod.snd '' (R '' Qbar)
  have hrectIncl : R '' Q ⊆ Set.Icc a b ×ˢ P := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨(htimeRect hy).1, ?_⟩
    exact ⟨R y, ⟨y, subset_closure hy, rfl⟩, rfl⟩
  have hPcompact' : IsCompact P := by simpa [P] using hPcompact
  obtain ⟨N, hN, hL2rect⟩ :=
    penaltyLimitPositiveTimeRegularity_rectangleUniformLpBound U qa qb hU γ ε hγ hε
      lam hlevel B hB w hw a b ha (by dsimp [a, b]; nlinarith [sq_nonneg r]) P hPcompact'
  have hd : 0 < d := by
    by_contra hd0
    have hd' : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  let drift : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    -gradient U (-z.2.q) - γ • z.2.p
  have hDriftBound :=
    penaltyLimitPositiveTimeRegularity_compactPatchDriftBound D hDopen U γ hLip
      Qbar hccompact hcD
  have hDriftMemBar : MemLp drift ⊤ (volume.restrict Qbar) := by
    simpa [GKEK.EssentiallyBoundedVectorOn, drift] using hDriftBound
  have hDriftMem : MemLp drift ⊤ (volume.restrict Q) :=
    hDriftMemBar.mono_measure (Measure.restrict_mono_set volume subset_closure)
  let M_B : ℝ := (eLpNormEssSup drift (volume.restrict Q)).toReal + 1
  have hMB : 0 ≤ M_B := by dsimp [M_B]; positivity
  have hDriftFinite : eLpNormEssSup drift (volume.restrict Q) < ⊤ := by
    rw [← eLpNorm_exponent_top hDriftMem.aestronglyMeasurable]
    exact hDriftMem.eLpNorm_lt_top
  have hDriftAE : ∀ᵐ z ∂volume.restrict Q, ‖drift z‖ ≤ M_B := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup drift (volume.restrict Q)] with z hz
    have hz' := ENNReal.toReal_mono (ne_of_lt hDriftFinite) hz
    have hnorm : ‖drift z‖ ≤ (eLpNormEssSup drift (volume.restrict Q)).toReal := by
      simpa using hz'
    exact hnorm.trans (by dsimp [M_B]; linarith)
  obtain ⟨α, C₀, hα, hαlt, hC₀⟩ :=
    GKEK.Internal.Regularity.localHolderInterface hd r₁ r γ ε M_B hr₁ hr₁r
      (mul_pos hγ hε) hMB
  have hC₀pos : 0 < C₀ := hC₀.1
  have hHolder := hC₀.2
  let Cpatch : ℝ := C₀ * (1 + ‖c.2.p‖) ^ α * (N + 1)
  have hCpatch : 0 < Cpatch := by
    dsimp [Cpatch]
    positivity
  have hpatchfactor : 0 ≤ C₀ * (1 + ‖c.2.p‖) ^ α := by positivity
  have hpatchNorm (k : {k : ℝ // 0 < k}) :
      (eLpNorm (fun z => w ε k.1 (R z).1 (R z).2) 2
        (volume.restrict Q)).toReal ≤ N := by
    let f : ℝ × GKEK.Phase d → ℝ := fun z => w ε k.1 z.1 z.2
    let Qimage : Set (ℝ × GKEK.Phase d) := R '' Q
    have hRrestrict := hRpres.restrict_preimage_emb hRemb Qimage
    have hpre : R ⁻¹' Qimage = Q := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        have : y = z := hRemb.injective hzy
        simpa [this] using hy
      · intro hz
        exact ⟨z, hz, rfl⟩
    have hRrestrict' : MeasurePreserving R (volume.restrict Q)
        (volume.restrict Qimage) := by simpa [hpre] using hRrestrict
    have hrect := hL2rect k
    have hrectMem : MemLp f 2 (volume.restrict (Set.Icc a b ×ˢ P)) := by
      change MemLp (Function.uncurry (w ε k.1)) 2
        (volume.restrict (Set.Icc a b ×ˢ P))
      exact hrect.1
    have himageMem : MemLp f 2 (volume.restrict Qimage) :=
      hrectMem.mono_measure (Measure.restrict_mono_set volume hrectIncl)
    have himageNorm : (eLpNorm f 2 (volume.restrict Qimage)).toReal ≤ N := by
      have hmono := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) f
        (Measure.restrict_mono_set volume hrectIncl)
      exact (ENNReal.toReal_mono (ne_of_lt hrectMem.eLpNorm_lt_top) hmono).trans hrect.2
    have hcomp : eLpNorm (f ∘ R) (2 : ℝ≥0∞) (volume.restrict Q) =
        eLpNorm f (2 : ℝ≥0∞) (volume.restrict Qimage) :=
      eLpNorm_comp_measurePreserving himageMem.aestronglyMeasurable hRrestrict'
    simpa [f, Qimage, Function.comp_def] using hcomp ▸ himageNorm
  have hdistR (z z' : ℝ × GKEK.Phase d) : dist (R z) (R z') = dist z z' := by
    have hphase (y y' : GKEK.Phase d) :
        dist (GKEK.Phase.mk (-y.q) y.p) (GKEK.Phase.mk (-y'.q) y'.p) = dist y y' := by
      rw [dist_eq_norm, dist_eq_norm]
      have hleft : GKEK.Phase.mk (-y.q) y.p =
          penaltyLimitPositiveTimeRegularity_phaseReflectionIso d y :=
        (penaltyLimitPositiveTimeRegularity_phaseReflectionIso_apply y).symm
      have hright : GKEK.Phase.mk (-y'.q) y'.p =
          penaltyLimitPositiveTimeRegularity_phaseReflectionIso d y' :=
        (penaltyLimitPositiveTimeRegularity_phaseReflectionIso_apply y').symm
      rw [hleft, hright, ← map_sub]
      exact (penaltyLimitPositiveTimeRegularity_phaseReflectionIso d).norm_map (y - y')
    simpa [Prod.dist_eq, Real.dist_eq, R] using
      congrArg (fun t : ℝ => max |z.1 - z'.1| t) (hphase z.2 z'.2)
  have hcontR (k : {k : ℝ // 0 < k}) :
      ContinuousOn (fun y => w ε k.1 (R y).1 (R y).2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hRmap : MapsTo R (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      intro y hy
      exact ⟨by simpa [R] using hy.1, Set.mem_univ _⟩
    change ContinuousOn ((Function.uncurry (w ε k.1)) ∘ R)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    exact (hw k.1 k.2).cont.comp hRcont.continuousOn hRmap
  have hpatchResult (k : {k : ℝ // 0 < k}) :
      ∃ g : ℝ × GKEK.Phase d → ℝ,
        ContinuousOn g (GKEK.kineticCylinder r₁ hr₁ c) ∧
        (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r₁ hr₁ c),
          g z = w ε k.1 (R z).1 (R z).2) ∧
        (∀ z ∈ GKEK.kineticCylinder r₁ hr₁ c, |g z| ≤ Cpatch) ∧
        (∀ z ∈ GKEK.kineticCylinder r₁ hr₁ c, ∀ z' ∈ GKEK.kineticCylinder r₁ hr₁ c,
          |g z - g z'| ≤ Cpatch * dist z z' ^ α) := by
    obtain ⟨G, hFlux⟩ := penaltyLimitPositiveTimeRegularity_actualExteriorFluxEquation
      U qa qb hU γ ε hγ hε lam B hB k.1 (w ε k.1) (hw k.1 k.2)
    let fR : ℝ × GKEK.Phase d → ℝ := fun y => w ε k.1 (R y).1 (R y).2
    have hEqD : GKEK.KineticLocalWeakEquation D' γ ε drift (fun _ => 0) fR
        (fun y => G (R y)) := by
      change GKEK.KineticLocalWeakEquation (R '' D) γ ε
        (fun y => -gradient U (-y.2.q) - γ • y.2.p) (fun _ => 0)
        (fun y => (w ε k.1) (R y).1 (R y).2) (fun y => G (R y)) at hFlux
      simpa [D, D', R, drift] using hFlux
    have hEqO := penaltyLimitPositiveTimeRegularity_localEquationRestrict
      hD'open hOopen hOsub γ ε drift (fun _ => 0) fR (fun y => G (R y)) hEqD
    have hgrad := hEqD.1
    have hGbar : MemLp (fun y => G (R y)) 2 (volume.restrict Qbar) :=
      hgrad.2.2.2.1 Qbar hccompact hcD
    have hGmem : MemLp (fun y => G (R y)) 2 (volume.restrict Q) :=
      hGbar.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hQfinite : volume Q < ⊤ := by
      calc
        volume Q ≤ volume Qbar := measure_mono subset_closure
        _ < ⊤ := hccompact.measure_lt_top
    letI penaltyLimitPositiveTimeRegularityPatchFiniteCylinder :
        IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.mpr hQfinite.ne
    have htop : GKEK.EssentiallyBoundedOn volume Q fR := by
      change MemLp fR ⊤ (volume.restrict Q)
      have hbound : ∀ᵐ y ∂volume.restrict Q,
          ‖fR y‖ ≤ max (Classical.choose (hw k.1 k.2).bdd) 0 := by
        let Cb := Classical.choose (hw k.1 k.2).bdd
        have hCb := Classical.choose_spec (hw k.1 k.2).bdd
        filter_upwards [ae_restrict_mem
          (penaltyLimitPositiveTimeRegularity_cylinderMeasurable r hr c)] with y hy
        rw [Real.norm_eq_abs]
        have hty : 0 < y.1 := (hD'pos (hcD (subset_closure hy))).1
        have hbound := hCb (R y).1 (by simpa [R] using hty.le) (R y).2
        dsimp [fR]
        rw [show (R y).1 = y.1 by rfl]
        exact hbound.trans (le_max_left _ _)
      exact MemLp.of_bound ((hw k.1 k.2).meas.comp hRmeas).aestronglyMeasurable.restrict
        _ hbound
    have hlocal : GKEK.IsKineticCylinderLocalWeakSolution r hr c γ ε drift
        (fun _ => 0) fR := by
      refine ⟨fun y => G (R y), hEqO, htop, hGmem, hDriftMem, ?_⟩
      change GKEK.EssentiallyBoundedOn volume Q (fun _ => (0 : ℝ))
      simp [GKEK.EssentiallyBoundedOn]
    obtain ⟨g, hgcont, hgae, hgsup, hgholder⟩ :=
      hHolder c drift (fun _ => 0) fR hlocal hDriftAE
    have hterm : (eLpNorm fR 2 (volume.restrict Q)).toReal +
        (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
          (volume.restrict Q)).toReal ≤ N + 1 := by
      have hzero : eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
          (volume.restrict Q) = 0 := by
        change eLpNorm (0 : (ℝ × GKEK.Phase d) → ℝ) ⊤ (volume.restrict Q) = 0
        exact eLpNorm_zero
      rw [hzero, ENNReal.toReal_zero]
      linarith [hpatchNorm k, hN]
    have hfactor : C₀ * (1 + ‖c.2.p‖) ^ α *
        ((eLpNorm fR 2 (volume.restrict Q)).toReal +
          (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
            (volume.restrict Q)).toReal) ≤ Cpatch := by
      calc
        _ ≤ C₀ * (1 + ‖c.2.p‖) ^ α * (N + 1) :=
          mul_le_mul_of_nonneg_left hterm hpatchfactor
        _ = Cpatch := rfl
    refine ⟨g, hgcont, hgae, ?_, ?_⟩
    · intro z hz
      exact (hgsup z hz).trans hfactor
    · intro z hz z' hz'
      have hfactor' : C₀ * (1 + ‖c.2.p‖) ^ α *
          ((eLpNorm fR 2 (volume.restrict Q)).toReal +
            (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
              (volume.restrict Q)).toReal) ≤ Cpatch := hfactor
      exact (hgholder z hz z' hz').trans
        (mul_le_mul_of_nonneg_right hfactor' (Real.rpow_nonneg (dist_nonneg) α))
  let g : {k : ℝ // 0 < k} → ℝ × GKEK.Phase d → ℝ := fun k =>
    Classical.choose (hpatchResult k)
  have hgspec k := Classical.choose_spec (hpatchResult k)
  have hEqOn (k : {k : ℝ // 0 < k}) :
      Set.EqOn (g k) (fun z => w ε k.1 (R z).1 (R z).2) V := by
    have hAE := hgspec k |>.2.1
    have hVAE : g k =ᵐ[volume.restrict V] (fun z => w ε k.1 (R z).1 (R z).2) := by
      exact hAE.filter_mono (ae_mono (Measure.restrict_mono_set volume hVClosed))
    have hcontRV : ContinuousOn (fun z => w ε k.1 (R z).1 (R z).2) V :=
      (hcontR k).mono (fun z hz => hD'pos (hVsub hz))
    exact penaltyLimitPositiveTimeRegularity_continuousEqOnOpen hVopen (g k)
      (fun z => w ε k.1 (R z).1 (R z).2) ((hgspec k).1.mono hVClosed) hcontRV hVAE
  refine ⟨α, Cpatch, Cpatch, V, hα, hαlt, hCpatch, le_of_lt hCpatch,
    hVopen, ?_, ?_, ?_⟩
  · simpa [V, r₁] using hxinner
  · intro k z hz
    have hval := (hgspec k).2.2.1 z (hVClosed hz)
    have heq : g k z = w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) := by
      simpa [R] using hEqOn k hz
    calc
      |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)| = |g k z| := by rw [← heq]
      _ ≤ Cpatch := hval
  · intro k z z' hz hz'
    have hzQ := hVClosed hz
    have hz'Q := hVClosed hz'
    have hl := (hgspec k).2.2.2 z hzQ z' hz'Q
    have heqz : g k z = w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) := by
      simpa [R] using hEqOn k hz
    have heqz' : g k z' = w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p) := by
      simpa [R] using hEqOn k hz'
    have hscaled : |g k z - g k z'| ≤ Cpatch * dist z z' ^ α := hl
    calc
      |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) -
          w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p)| =
          |g k z - g k z'| := by rw [← heqz, ← heqz']
      _ ≤ Cpatch * dist z z' ^ α := hscaled

/-- The positive time regularity step in the proof of Proposition (prop:ek-penalty-limit); uniform
exterior Hölder control for penalized killed evolutions on compact positive-time sets. -/
theorem penaltyLimitPositiveTimeRegularity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ K, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Bᶜ →
      ∃ α : ℝ, ∃ C : ℝ, 0 < α ∧ 0 < C ∧
        ∀ k : {k : ℝ // 0 < k}, ∀ z z' : ℝ × GKEK.Phase d,
          z ∈ K → z' ∈ K →
          |w ε k.1 z.1 z.2 - w ε k.1 z'.1 z'.2| ≤ C * dist z z' ^ α := by
  intro K hK hKD
  classical
  let R : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)
  have hRinv : ∀ z, R (R z) = z := by
    intro z
    apply Prod.ext
    · rfl
    · change GKEK.Phase.mk (- (GKEK.Phase.mk (-z.2.q) z.2.p).q)
        (GKEK.Phase.mk (-z.2.q) z.2.p).p = z.2
      have hq : (GKEK.Phase.mk (-z.2.q) z.2.p).q = -z.2.q := by
        simp [GKEK.Phase.q, GKEK.Phase.mk]
      have hp : (GKEK.Phase.mk (-z.2.q) z.2.p).p = z.2.p := by
        simp [GKEK.Phase.p, GKEK.Phase.mk]
      rw [hq, hp, neg_neg]
      apply WithLp.ofLp_injective
      rfl
  have hRcont : Continuous R := by
    have hp : Continuous (fun y : GKEK.Phase d =>
        GKEK.Phase.mk (-y.q) y.p) :=
      (penaltyLimitPositiveTimeRegularity_phaseReflectionIso d).continuous
    exact continuous_fst.prodMk (hp.comp continuous_snd)
  have hRdist (z z' : ℝ × GKEK.Phase d) : dist (R z) (R z') = dist z z' := by
    have hphase (y y' : GKEK.Phase d) :
        dist (GKEK.Phase.mk (-y.q) y.p) (GKEK.Phase.mk (-y'.q) y'.p) = dist y y' := by
      rw [dist_eq_norm, dist_eq_norm]
      have hleft : GKEK.Phase.mk (-y.q) y.p =
          penaltyLimitPositiveTimeRegularity_phaseReflectionIso d y :=
        (penaltyLimitPositiveTimeRegularity_phaseReflectionIso_apply y).symm
      have hright : GKEK.Phase.mk (-y'.q) y'.p =
          penaltyLimitPositiveTimeRegularity_phaseReflectionIso d y' :=
        (penaltyLimitPositiveTimeRegularity_phaseReflectionIso_apply y').symm
      rw [hleft, hright, ← map_sub]
      exact (penaltyLimitPositiveTimeRegularity_phaseReflectionIso d).norm_map (y - y')
    simpa [Prod.dist_eq, Real.dist_eq, R] using
      congrArg (fun t : ℝ => max |z.1 - z'.1| t) (hphase z.2 z'.2)
  by_cases hKn : K.Nonempty
  · let K' : Set (ℝ × GKEK.Phase d) := R '' K
    have hK'compact : IsCompact K' := by
      simpa [K'] using hK.image hRcont
    have hK'nonempty : K'.Nonempty := by
      rcases hKn with ⟨z, hz⟩
      exact ⟨R z, ⟨z, hz, rfl⟩⟩
    have hK'D : K' ⊆ R '' (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨z, hKD hz, rfl⟩
    have hpatch (x : K') :=
      penaltyLimitPositiveTimeRegularity_patchHolder U qa qb hU γ ε hγ hε
        lam hlevel B hB w hw x.1 (hK'D x.2)
    let αp : K' → ℝ := fun x => Classical.choose (hpatch x)
    have hCexists (x : K') : ∃ C M : ℝ, ∃ V : Set (ℝ × GKEK.Phase d),
        0 < αp x ∧ αp x < 1 ∧ 0 < C ∧ 0 ≤ M ∧ IsOpen V ∧ x.1 ∈ V ∧
        (∀ k : {k : ℝ // 0 < k}, ∀ z, z ∈ V →
          |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)| ≤ M) ∧
        (∀ k : {k : ℝ // 0 < k}, ∀ z z', z ∈ V → z' ∈ V →
          |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) -
            w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p)| ≤ C * dist z z' ^ αp x) :=
      Classical.choose_spec (hpatch x)
    let Cp : K' → ℝ := fun x => Classical.choose (hCexists x)
    have hMexists (x : K') : ∃ M : ℝ, ∃ V : Set (ℝ × GKEK.Phase d),
        0 < αp x ∧ αp x < 1 ∧ 0 < Cp x ∧ 0 ≤ M ∧ IsOpen V ∧ x.1 ∈ V ∧
        (∀ k : {k : ℝ // 0 < k}, ∀ z, z ∈ V →
          |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)| ≤ M) ∧
        (∀ k : {k : ℝ // 0 < k}, ∀ z z', z ∈ V → z' ∈ V →
          |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) -
            w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p)| ≤ Cp x * dist z z' ^ αp x) :=
      Classical.choose_spec (hCexists x)
    let Mp : K' → ℝ := fun x => Classical.choose (hMexists x)
    have hVexists (x : K') : ∃ V : Set (ℝ × GKEK.Phase d),
        0 < αp x ∧ αp x < 1 ∧ 0 < Cp x ∧ 0 ≤ Mp x ∧ IsOpen V ∧ x.1 ∈ V ∧
        (∀ k : {k : ℝ // 0 < k}, ∀ z, z ∈ V →
          |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)| ≤ Mp x) ∧
        (∀ k : {k : ℝ // 0 < k}, ∀ z z', z ∈ V → z' ∈ V →
          |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) -
            w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p)| ≤ Cp x * dist z z' ^ αp x) :=
      Classical.choose_spec (hMexists x)
    let Vp : K' → Set (ℝ × GKEK.Phase d) := fun x => Classical.choose (hVexists x)
    have hspec (x : K') := Classical.choose_spec (hVexists x)
    have hαposx (x : K') : 0 < αp x := (hspec x).1
    have hαltx (x : K') : αp x < 1 := (hspec x).2.1
    have hCposx (x : K') : 0 < Cp x := (hspec x).2.2.1
    have hMnonnegx (x : K') : 0 ≤ Mp x := (hspec x).2.2.2.1
    have hVopenx (x : K') : IsOpen (Vp x) := (hspec x).2.2.2.2.1
    have hVcenterx (x : K') : x.1 ∈ Vp x := (hspec x).2.2.2.2.2.1
    have hpointx (x : K') (k : {k : ℝ // 0 < k}) (z : ℝ × GKEK.Phase d)
        (hz : z ∈ Vp x) :
        |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)| ≤ Mp x :=
      (hspec x).2.2.2.2.2.2.1 k z hz
    have hlocalx (x : K') (k : {k : ℝ // 0 < k}) (z z' : ℝ × GKEK.Phase d)
        (hz : z ∈ Vp x) (hz' : z' ∈ Vp x) :
        |w ε k.1 z.1 (GKEK.Phase.mk (-z.2.q) z.2.p) -
          w ε k.1 z'.1 (GKEK.Phase.mk (-z'.2.q) z'.2.p)| ≤ Cp x * dist z z' ^ αp x :=
      (hspec x).2.2.2.2.2.2.2 k z z' hz hz'
    obtain ⟨coverFin, hcover⟩ := hK'compact.elim_finite_subcover Vp hVopenx (by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hVcenterx ⟨y, hy⟩⟩)
    let S := {x : K' // x ∈ coverFin}
    letI penaltyLimitPositiveTimeRegularityPatchCoverFintype : Fintype S :=
      Fintype.ofFinset coverFin (by intro x; rfl)
    obtain ⟨y, hy⟩ := hK'nonempty
    obtain ⟨x₀, hx₀, hyV⟩ := Set.mem_iUnion₂.mp (hcover hy)
    have hF : (Finset.univ : Finset S).Nonempty :=
      ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
    let F : Finset S := Finset.univ
    let α : ℝ := F.inf' hF (fun i => αp i.1)
    have hα : 0 < α := by
      dsimp [α, F]
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact hαposx i.1
    have hαle (i : S) : α ≤ αp i.1 := by
      dsimp [α, F]
      exact Finset.inf'_le (fun j => αp j.1) (Finset.mem_univ i)
    let Cmax : ℝ := F.sup' hF (fun i => Cp i.1)
    let Mmax : ℝ := F.sup' hF (fun i => Mp i.1)
    have hCpmax (i : S) : Cp i.1 ≤ Cmax := by
      dsimp [Cmax, F]
      exact Finset.le_sup' (fun j => Cp j.1) (Finset.mem_univ i)
    have hMpmax (i : S) : Mp i.1 ≤ Mmax := by
      dsimp [Mmax, F]
      exact Finset.le_sup' (fun j => Mp j.1) (Finset.mem_univ i)
    have hCmaxpos : 0 < Cmax := by
      obtain ⟨i, hi⟩ := hF
      exact (hCposx i.1).trans_le (hCpmax i)
    have hMmaxnonneg : 0 ≤ Mmax := by
      obtain ⟨i, hi⟩ := hF
      exact (hMnonnegx i.1).trans (hMpmax i)
    let Cglobal : ℝ := max Cmax (2 * Mmax)
    have hCglobal : 0 < Cglobal := by
      dsimp [Cglobal]
      exact lt_of_lt_of_le hCmaxpos (le_max_left _ _)
    have hCpi (i : S) : Cp i.1 ≤ Cglobal :=
      (hCpmax i).trans (le_max_left _ _)
    have hselect (x : K') : ∃ i : S, x.1 ∈ Vp i.1 := by
      obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.mp (hcover x.2)
      exact ⟨⟨i, hi⟩, hiy⟩
    let pick (x : K') : S := Classical.choose (hselect x)
    have hpickspec (x : K') : x.1 ∈ Vp (pick x).1 := Classical.choose_spec (hselect x)
    let Vfun : K' → Set (ℝ × GKEK.Phase d) := fun x => Vp (pick x).1
    have hVfunopen (x : K') : IsOpen (Vfun x) := by
      simp only [Vfun]
      exact hVopenx (pick x).1
    have hVfunself (x : K') : x.1 ∈ Vfun x := by
      simp only [Vfun]
      exact hpickspec x
    let f : {k : ℝ // 0 < k} → ℝ × GKEK.Phase d → ℝ := fun k z =>
      w ε k.1 (R z).1 (R z).2
    have hMbound (k : {k : ℝ // 0 < k}) (z : ℝ × GKEK.Phase d)
        (hz : z ∈ K') : |f k z| ≤ Mmax := by
      let i : S := pick ⟨z, hz⟩
      have hiv : z ∈ Vp i.1 := hpickspec ⟨z, hz⟩
      have hval := hpointx i.1 k z hiv
      change |w ε k.1 (R z).1 (R z).2| ≤ Mmax
      simpa [R] using hval.trans (hMpmax i)
    have hlocal (k : {k : ℝ // 0 < k}) (x : K') (z z' : ℝ × GKEK.Phase d)
        (hz : z ∈ K') (hz' : z' ∈ K') (hzV : z ∈ Vfun x) (hz'V : z' ∈ Vfun x) :
        |f k z - f k z'| ≤ Cglobal * dist z z' ^ α := by
      let i : S := pick x
      have hzVp : z ∈ Vp i.1 := by change z ∈ Vp (pick x).1 at hzV; exact hzV
      have hz'Vp : z' ∈ Vp i.1 := by change z' ∈ Vp (pick x).1 at hz'V; exact hz'V
      have hlocal0 := hlocalx i.1 k z z' hzVp hz'Vp
      have hcoeff : Cp i.1 ≤ Cglobal := hCpi i
      have hcoeff0 : 0 ≤ Cp i.1 := (hCposx i.1).le
      by_cases hclose : dist z z' ≤ 1
      · have hpow : dist z z' ^ αp i.1 ≤ dist z z' ^ α :=
          Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg) hclose
            (hα.le) (hαle i)
        calc
          |f k z - f k z'| ≤ Cp i.1 * dist z z' ^ αp i.1 := by
            simpa [f, R] using hlocal0
          _ ≤ Cp i.1 * dist z z' ^ α :=
            mul_le_mul_of_nonneg_left hpow hcoeff0
          _ ≤ Cglobal * dist z z' ^ α :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (dist_nonneg) α)
      · have hfar : 1 ≤ dist z z' := le_of_not_ge hclose
        have hpow : 1 ≤ dist z z' ^ α := by
          rw [← Real.rpow_zero (dist z z')]
          exact Real.rpow_le_rpow_of_exponent_le hfar hα.le
        have hdiff : |f k z - f k z'| ≤ 2 * Mmax := by
          calc
            |f k z - f k z'| ≤ |f k z| + |f k z'| := abs_sub _ _
            _ ≤ Mmax + Mmax := add_le_add (hMbound k z hz) (hMbound k z' hz')
            _ = 2 * Mmax := by ring
        calc
          |f k z - f k z'| ≤ 2 * Mmax := hdiff
          _ ≤ Cglobal := le_max_right _ _
          _ = Cglobal * 1 := by ring
          _ ≤ Cglobal * dist z z' ^ α :=
            mul_le_mul_of_nonneg_left hpow hCglobal.le
    obtain ⟨Cfinal, hCfinal, hglobal⟩ :=
      penaltyLimitPositiveTimeRegularity_uniformCompactHolderFromLocal hK'compact
        α Cglobal hα hCglobal Vfun hVfunopen hVfunself f Mmax hMmaxnonneg
        hMbound hlocal
    refine ⟨α, Cfinal, hα, hCfinal, ?_⟩
    intro k z z' hz hz'
    have hRz : R z ∈ K' := ⟨z, hz, rfl⟩
    have hRz' : R z' ∈ K' := ⟨z', hz', rfl⟩
    have hfun (y : ℝ × GKEK.Phase d) : f k (R y) = w ε k.1 y.1 y.2 := by
      change w ε k.1 (R (R y)).1 (R (R y)).2 = w ε k.1 y.1 y.2
      rw [hRinv y]
    calc
      |w ε k.1 z.1 z.2 - w ε k.1 z'.1 z'.2| =
          |f k (R z) - f k (R z')| := by rw [hfun z, hfun z']
      _ ≤ Cfinal * dist (R z) (R z') ^ α := hglobal k (R z) (R z') hRz hRz'
      _ = Cfinal * dist z z' ^ α := by rw [hRdist]
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro k z z' hz hz'
    exact (hKn ⟨z, hz⟩).elim

end GKEK.Internal.Assembly

end
