/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations

/-! # Nonnegative subsolutions for the penalized evolution -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Distributions Laplacian

namespace GKEK.Internal.Assembly

private theorem penaltyLimitPositiveDimension {d : ℕ} {U : GKEK.Pos d → ℝ}
    {qa qb : GKEK.Pos d} (hU : GKEK.Standing U qa qb) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hU.ne (Subsingleton.elim _ _)

private theorem penaltyLimitQuadraticConfinement {d : ℕ} {U : GKEK.Pos d → ℝ}
    {qa qb : GKEK.Pos d} (hU : GKEK.Standing U qa qb) :
    GKEK.Internal.Cauchy.QuadraticallyConfined U := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

private theorem penaltyLimitTerminalMeasurable {d : ℕ} (U : GKEK.Pos d → ℝ)
    (lam : ℝ) (qb : GKEK.Pos d) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) : MeasurableSet B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hBeq⟩
  rw [hBeq]
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hqdiff : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hptilt : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hqdiff)
  have henergy : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hqdiff).pow 2 |>.add ((continuous_norm.comp hptilt).pow 2)
  exact (isClosed_le henergy continuous_const).measurableSet

set_option linter.style.haveILetI false in
private theorem penaltyLimitGradientMemLp {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T : ℝ) (G : ℝ → GKEK.Phase d → GKEK.Pos d)
    (hGmeas : Measurable (Function.uncurry G))
    (hGenergy : ∫⁻ t in Set.Icc 0 T, ∫⁻ x,
      ‖G t x‖ₑ ^ (2 : ℕ) ∂GKEK.gibbs U ε ∂volume < ⊤) :
    MemLp (fun z : ℝ × GKEK.Phase d => G z.1 z.2) (2 : ℝ≥0∞)
      ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let Gsp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G z.1 z.2
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Set.Ioo 0 T)).prod μ
  let instPenaltyLimitGibbsSFinite : SFinite μ := by
    dsimp [μ, GKEK.gibbs]
    infer_instance
  have hGae : AEStronglyMeasurable Gsp ν := by
    change AEStronglyMeasurable (Function.uncurry G) ν
    exact hGmeas.aestronglyMeasurable
  have hTonelli :
      ∫⁻ z, ‖Gsp z‖ₑ ^ (2 : ℕ) ∂ν =
        ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖G t x‖ₑ ^ (2 : ℕ) ∂μ ∂volume := by
    simpa [ν, μ, Gsp, Function.uncurry] using
      (MeasureTheory.lintegral_prod
        (μ := volume.restrict (Set.Ioo 0 T)) (ν := μ)
        (fun z : ℝ × GKEK.Phase d => ‖Gsp z‖ₑ ^ (2 : ℕ))
        (hGae.eNorm.pow_const 2))
  have hFinite : ∫⁻ z, ‖Gsp z‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν < ⊤ := by
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    calc
      ∫⁻ z, ‖Gsp z‖ₑ ^ (2 : ℝ) ∂ν =
          ∫⁻ z, ‖Gsp z‖ₑ ^ (2 : ℕ) ∂ν := by
        apply lintegral_congr
        intro z
        simp
      _ =
          ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖G t x‖ₑ ^ (2 : ℕ) ∂μ ∂volume := hTonelli
      _ = ∫⁻ t in Set.Icc 0 T, ∫⁻ x, ‖G t x‖ₑ ^ (2 : ℕ) ∂μ ∂volume := by
        rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      _ < ⊤ := by simpa [μ] using hGenergy
  rw [MeasureTheory.memLp_iff]
  exact (MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hGae).2 hFinite

set_option linter.style.haveILetI false in
private theorem penaltyLimitLocallyIntegrableOfLocallyMemLp {d : ℕ} {D : Set (ℝ × GKEK.Phase d)}
    (hD : IsOpen D) (β : Type*) [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : ℝ × GKEK.Phase d → β) (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instPenaltyLimitFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem penaltyLimitSetIntegralEqIntegralOfZeroOff {α β : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {μ : Measure α} {D : Set α} (hD : MeasurableSet D) (f : α → β)
    (hzero : ∀ x, x ∉ D → f x = 0) :
    ∫ x in D, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hD]
  congr 1
  funext x
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hzero x hx]

set_option linter.style.haveILetI false in
private theorem penaltyLimitLocalMomentumGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hDivergence : GKEK.gibbsTotalMass U ε < ⊤ ∧
      ∀ K : Set (GKEK.Phase d), IsCompact K →
        ∃ a b, 0 < a ∧ a ≤ b ∧ ∀ x ∈ K,
          a ≤ GKEK.gibbsDensity U ε x ∧ GKEK.gibbsDensity U ε x ≤ b)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (humeas : Measurable u) (hGmeas : Measurable G)
    (hGmem : MemLp G 2 ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (huBound : ∃ C, ∀ z, z.1 ∈ Set.Icc 0 T → |u z| ≤ C)
    (hgrad : ∀ ψ, GKEK.IsTest ψ → tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.univ →
      ∫ z, u z • GKEK.gradP ψ z ∂volume = -∫ z, ψ z • G z ∂volume) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have huLocal : GKEK.LocallyMemLpOn volume D u := by
    intro K hK hKD
    obtain ⟨C, hC⟩ := huBound
    letI instPenaltyLimitFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact MeasureTheory.MemLp.of_bound humeas.aestronglyMeasurable C <| by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
      have hzD := hKD hzK
      simpa [Real.norm_eq_abs] using
        hC z ⟨hzD.1.1.le, hzD.1.2.le⟩
  have hGLocal : GKEK.LocallyMemLpOn volume D G := by
    intro K hK hKD
    let Kp : Set (GKEK.Phase d) := Prod.snd '' K
    have hKp : IsCompact Kp := hK.image continuous_snd
    have hKpMeas : MeasurableSet Kp := hKp.measurableSet
    obtain ⟨m, b, hm, _, hρ⟩ := hDivergence.2 Kp hKp
    have hslab := GKEK.Internal.Cauchy.lionsForcePairingGibbsSlabLp
      U ε T m hε hLip hm Kp hKpMeas (fun x hx => (hρ x hx).1) G hGmem
    have hsub : K ⊆ Set.Ioo 0 T ×ˢ Kp := by
      intro z hz
      exact ⟨(hKD hz).1, ⟨z, hz, rfl⟩⟩
    have hvolprod :
        (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Kp) =
          volume.restrict (Set.Ioo 0 T ×ˢ Kp) := by
      simpa only [Measure.volume_eq_prod] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (GKEK.Phase d))) (Set.Ioo 0 T) Kp)
    have hmeasle : volume.restrict K ≤
        (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Kp) := by
      rw [hvolprod]
      exact Measure.restrict_mono_set volume hsub
    change MemLp G 2 (volume.restrict K)
    exact (hslab.1).mono_measure hmeasle
  have huLocInt : LocallyIntegrableOn u D volume :=
    penaltyLimitLocallyIntegrableOfLocallyMemLp hDopen ℝ u huLocal
  have hGLocInt : LocallyIntegrableOn G D volume :=
    penaltyLimitLocallyIntegrableOfLocallyMemLp hDopen (GKEK.Pos d) G hGLocal
  refine ⟨hDopen,
    hGmeas.aestronglyMeasurable.mono_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self),
    huLocal, hGLocal, ?_⟩
  intro ψ hψ hψD i
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hKD : K ⊆ D := hψD
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hgradCont : Continuous (GKEK.gradP ψ) := hderiv.2.2.1.1.continuous
  have hgradSupport : tsupport (GKEK.gradP ψ) ⊆ K := hderiv.2.2.1.2
  have hψZero : ∀ z ∉ D, ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψD hz'))
  have hgradZero : ∀ z ∉ D, GKEK.gradP ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψD (hgradSupport hz')))
  let fL : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => u z • GKEK.gradP ψ z
  let fR : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ψ z • G z
  have hfLloc : LocallyIntegrableOn fL D volume :=
    LocallyIntegrableOn.smul_continuousOn hDopen.isLocallyClosed huLocInt
      hgradCont.continuousOn
  have hfRloc : LocallyIntegrableOn fR D volume :=
    LocallyIntegrableOn.continuousOn_smul hDopen.isLocallyClosed hGLocInt
      hψ.1.continuous.continuousOn
  have hfLon : IntegrableOn fL K volume := hfLloc.integrableOn_compact_subset hKD hK
  have hfRon : IntegrableOn fR K volume := hfRloc.integrableOn_compact_subset hKD hK
  have hfLsupport : Function.support fL ⊆ K :=
    (subset_tsupport fL).trans (tsupport_smul_subset_right u (GKEK.gradP ψ) |>.trans hgradSupport)
  have hfRsupport : Function.support fR ⊆ K :=
    (subset_tsupport fR).trans (tsupport_smul_subset_left ψ G)
  have hfLint : Integrable fL volume :=
    (integrableOn_iff_integrable_of_support_subset hfLsupport).mp hfLon
  have hfRint : Integrable fR volume :=
    (integrableOn_iff_integrable_of_support_subset hfRsupport).mp hfRon
  have hleft : ∫ z, fL z ∂volume = ∫ z in D, fL z ∂volume := by
    symm
    exact penaltyLimitSetIntegralEqIntegralOfZeroOff hDopen.measurableSet fL
      (fun z hz => by
        change u z • GKEK.gradP ψ z = 0
        rw [hgradZero z hz, smul_zero])
  have hright : ∫ z, fR z ∂volume = ∫ z in D, fR z ∂volume := by
    symm
    exact penaltyLimitSetIntegralEqIntegralOfZeroOff hDopen.measurableSet fR
      (fun z hz => by
        change ψ z • G z = 0
        rw [hψZero z hz, zero_smul])
  have hψPositive : tsupport ψ ⊆ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro ⟨t, x⟩ hz
    exact ⟨(Set.mem_Ioo.mp (hψD hz).1).1, Set.mem_univ _⟩
  have hglobal := hgrad ψ hψ hψPositive
  have hvec : ∫ z in D, fL z ∂volume = -∫ z in D, fR z ∂volume := by
    calc
      ∫ z in D, fL z ∂volume = ∫ z, fL z ∂volume := hleft.symm
      _ = -∫ z, fR z ∂volume := by simpa [fL, fR] using hglobal
      _ = -∫ z in D, fR z ∂volume := by rw [hright]
  let L : GKEK.Pos d →L[ℝ] ℝ := (EuclideanSpace.proj i).toContinuousLinearMap
  have hcoord := congrArg L hvec
  have hprojL : L (∫ z in D, fL z ∂volume) =
      ∫ z in D, L (fL z) ∂volume := by
    rw [← L.integral_comp_comm hfLint.restrict]
  have hprojR : L (-∫ z in D, fR z ∂volume) =
      -∫ z in D, L (fR z) ∂volume := by
    rw [map_neg, ← L.integral_comp_comm hfRint.restrict]
  have hcoord' : ∫ z in D, L (fL z) ∂volume =
      -∫ z in D, L (fR z) ∂volume := by
    calc
      ∫ z in D, L (fL z) ∂volume = L (∫ z in D, fL z ∂volume) := hprojL.symm
      _ = L (-∫ z in D, fR z ∂volume) := hcoord
      _ = -∫ z in D, L (fR z) ∂volume := hprojR
  have hcomponent : ∀ z, GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
    intro z
    unfold GKEK.gradP GKEK.spacetimeMomentumPartial
    change (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i = _
    calc
      _ = inner ℝ (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p) (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left
  calc
    ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
        -∫ z in D, ψ z * G z i ∂volume := by
      simpa [L, fL, fR, EuclideanSpace.proj, PiLp.proj_apply, hcomponent, smul_eq_mul] using hcoord'
    _ = -∫ z in D, G z i * ψ z ∂volume := by
      congr 1
      apply setIntegral_congr_fun hDopen.measurableSet
      intro z hz
      ring

private theorem penaltyLimitDifferentialCongr {d : ℕ}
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
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hc.tendsto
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

private theorem penaltyLimitTimeCutoff {d : ℕ} {T : ℝ} (hT : 0 < T)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsTest ψ)
    (hsep : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∃ (a b : ℝ) (η : ℝ → ℝ), 0 < a ∧ a < T ∧ T < b ∧ ContDiff ℝ ∞ η ∧
      (∀ t, t ≤ a → η t = 1) ∧ (∀ t, b ≤ t → η t = 0) ∧
      ∀ z ∈ tsupport ψ, z.1 ≤ a ∨ b ≤ z.1 := by
  let times : Set ℝ := Prod.fst '' tsupport ψ
  have htimes : IsCompact times := hψ.2.image continuous_fst
  have htimesClosed : IsClosed times := htimes.isClosed
  have hTnot : T ∉ times := by
    rintro ⟨z, hz, hzt⟩
    have hzT : z ∈ {T} ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      exact ⟨hzt, Set.mem_univ _⟩
    exact (Set.disjoint_left.mp hsep) hz hzT
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp htimesClosed.isOpen_compl T hTnot
  let δ₀ : ℝ := min δ (T / 2)
  let a : ℝ := T - δ₀
  let b : ℝ := T + δ₀
  let η : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - a) / (b - a))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀δ : δ₀ ≤ δ := by dsimp [δ₀]; exact min_le_left _ _
  have hδ₀T : δ₀ ≤ T / 2 := by dsimp [δ₀]; exact min_le_right _ _
  have ha : 0 < a := by dsimp [a]; linarith
  have haT : a < T := by dsimp [a]; linarith
  have hTb : T < b := by dsimp [b]; linarith
  have hba : 0 < b - a := by dsimp [a, b]; linarith
  have hη : ContDiff ℝ ∞ η := by
    dsimp [η]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (b - a)))
  have hηone : ∀ t, t ≤ a → η t = 1 := by
    intro t ht
    dsimp [η]
    rw [Real.smoothTransition.zero_of_nonpos]
    · simp
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (le_of_lt hba)
  have hηzero : ∀ t, b ≤ t → η t = 0 := by
    intro t ht
    dsimp [η]
    have harg : 1 ≤ (t - a) / (b - a) := by
      apply (one_le_div hba).2
      dsimp [a, b] at ht ⊢
      linarith
    rw [Real.smoothTransition.one_of_one_le harg]
    ring
  have hbranch : ∀ z ∈ tsupport ψ, z.1 ≤ a ∨ b ≤ z.1 := by
    intro z hz
    have hztime : z.1 ∈ times := ⟨z, hz, rfl⟩
    by_cases hlow : z.1 ≤ a
    · exact Or.inl hlow
    · right
      by_contra hhigh
      have hleft : a < z.1 := lt_of_not_ge hlow
      have hright : z.1 < b := lt_of_not_ge hhigh
      have hdist : dist z.1 T < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> dsimp [a, b] at hleft hright ⊢ <;> linarith
      have hballmem : z.1 ∈ Metric.ball T δ := by
        rw [Metric.mem_ball]
        exact hdist.trans_le hδ₀δ
      exact (hball hballmem) hztime
  exact ⟨a, b, η, ha, haT, hTb, hη, hηone, hηzero, hbranch⟩

private theorem penaltyLimitFiniteStripWeak {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k T : ℝ) (B : Set (GKEK.Phase d))
    (hT : 0 < T) (w : ℝ → GKEK.Phase d → ℝ)
    (hpen : GKEK.IsPenalizedSolution U γ ε B k w) :
    GKEK.KineticCauchyWeakForm .forward U γ ε T
      (Bᶜ.indicator 1) (fun _ => 0)
      (fun x => k * B.indicator 1 x) w := by
  intro ψ hψstrip
  rcases hψstrip with ⟨hψ, hsep⟩
  obtain ⟨a, b, η, ha, haT, hTb, hη, hηone, hηzero, hbranch⟩ :=
    penaltyLimitTimeCutoff hT ψ hψ hsep
  let ψlo : ℝ × GKEK.Phase d → ℝ := fun z => ψ z * η z.1
  have hηsp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => η z.1) :=
    hη.comp contDiff_fst
  have hψlo : GKEK.IsTest ψlo := by
    refine ⟨?_, ?_⟩
    · simpa [ψlo] using hψ.1.mul hηsp
    · change HasCompactSupport (ψ * fun z => η z.1)
      exact hψ.2.mul_right
  have hψloSupport : tsupport ψlo ⊆ Set.Iic a ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    have hsupport : Function.support ψlo ⊆
        Set.Iic a ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      intro z hz
      have hzprod : ψ z * η z.1 ≠ 0 := by
        simpa [ψlo, Function.mem_support] using hz
      have hψnz : ψ z ≠ 0 := by
        intro heq
        exact hzprod (by simp [heq])
      have hzψ : z ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hψnz)
      rcases hbranch z hzψ with hzlo | hzhi
      · exact ⟨hzlo, Set.mem_univ _⟩
      · have hηz := hηzero z.1 hzhi
        exact (hzprod (by simp [hηz])).elim
    change closure (Function.support ψlo) ⊆ _
    exact closure_minimal hsupport (isClosed_Iic.prod isClosed_univ)
  have hbelow : ∀ z, z.1 < T → ψlo z = ψ z := by
    intro z hzt
    by_cases hzero : ψ z = 0
    · simp [ψlo, hzero]
    · have hzψ : z ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hzero)
      rcases hbranch z hzψ with hzlo | hzhi
      · simp [ψlo, hηone z.1 hzlo]
      · exact (not_lt_of_ge hzhi (lt_trans hzt hTb)).elim
  have hinitial : ∀ x, ψlo (0, x) = ψ (0, x) := by
    intro x
    exact hbelow (0, x) hT
  have hdiff : ∀ z, z.1 < T →
      GKEK.dT ψlo z = GKEK.dT ψ z ∧
        GKEK.adjOp U γ ε ψlo z = GKEK.adjOp U γ ε ψ z := by
    intro z hzT
    have hopen : IsOpen {y : ℝ × GKEK.Phase d | y.1 < T} :=
      isOpen_lt continuous_fst continuous_const
    have hnear : ψlo =ᶠ[𝓝 z] ψ := by
      filter_upwards [hopen.mem_nhds hzT] with y hy
      exact hbelow y hy
    have hc := penaltyLimitDifferentialCongr ψlo ψ z hnear
    refine ⟨hc.1, ?_⟩
    simp [GKEK.adjOp, hc.2.1, hc.2.2.1, hc.2.2.2]
  have htestEq : ∫ t in Set.Ioo 0 T, ∫ x,
      w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
        k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε ∂volume =
      ∫ t in Set.Ioo 0 T, ∫ x,
        w t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
          k * B.indicator 1 x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply integral_congr_ae
    filter_upwards with x
    have h := hdiff (t, x) ht.2
    rw [h.1, h.2, hbelow (t, x) ht.2]
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψlo hψlo.1
  have hdtSupport := hderiv.1.2
  have hqSupport := hderiv.2.1.2
  have hpSupport := hderiv.2.2.1.2
  have hlapSupport := hderiv.2.2.2.2
  have hzeroAbove : ∀ t, T ≤ t →
      ∫ x, w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
        k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε = 0 := by
    intro t ht
    have hpoint : ∀ x, -GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
        k * B.indicator 1 x * ψlo (t, x) = 0 := by
      intro x
      have hznot : (t, x) ∉ tsupport ψlo := by
        intro hz
        have hzt := hψloSupport hz
        have : t ≤ a := by exact hzt.1
        exact (not_lt_of_ge this) (lt_of_lt_of_le haT ht)
      have hψzero : ψlo (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => hznot hz)
      have hdt : GKEK.dT ψlo (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => hznot (hdtSupport hz))
      have hq : GKEK.gradQ ψlo (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => hznot (hqSupport hz))
      have hp : GKEK.gradP ψlo (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => hznot (hpSupport hz))
      have hlap : GKEK.lapP ψlo (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => hznot (hlapSupport hz))
      simp [GKEK.adjOp, hψzero, hdt, hq, hp, hlap]
    calc
      ∫ x, w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
          k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε =
        ∫ x, (0 : ℝ) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hpoint x]
          simp
      _ = 0 := by simp
  have hstripTime : ∫ t in Set.Ioi 0, ∫ x,
      w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
        k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε ∂volume =
      ∫ t in Set.Ioo 0 T, ∫ x,
        w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
          k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (by intro t ht; exact (Set.mem_Ioo.mp ht).1)
    intro t ht
    have htT : T ≤ t := by
      by_contra hnot
      exact ht.2 ⟨(Set.mem_Ioi.mp ht.1), lt_of_not_ge hnot⟩
    exact hzeroAbove t htT
  have hweakGlobal := hpen.weak ψlo hψlo
  have hweakStrip : ∫ t in Set.Ioo 0 T, ∫ x,
      w t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
        k * B.indicator 1 x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
      ∫ x, (Bᶜ).indicator 1 x * ψ (0, x) ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ t in Set.Ioo 0 T, ∫ x,
          w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
            k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε ∂volume := htestEq.symm
      _ = ∫ t in Set.Ioi 0, ∫ x,
          w t x * (-GKEK.dT ψlo (t, x) - GKEK.adjOp U γ ε ψlo (t, x) +
            k * B.indicator 1 x * ψlo (t, x)) ∂GKEK.gibbs U ε ∂volume := hstripTime.symm
      _ = ∫ x, (Bᶜ).indicator 1 x * ψlo (0, x) ∂GKEK.gibbs U ε := hweakGlobal
      _ = ∫ x, (Bᶜ).indicator 1 x * ψ (0, x) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hinitial x]
  simpa [GKEK.gibbsAdjointTestOperator, GKEK.KineticOperatorDirection.forward] using hweakStrip

set_option linter.style.haveILetI false in
private theorem penaltyLimitCauchySolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B)
    (hDivergence : GKEK.gibbsTotalMass U ε < ⊤ ∧
      ∀ K : Set (GKEK.Phase d), IsCompact K →
        ∃ a b, 0 < a ∧ a ≤ b ∧ ∀ x ∈ K,
          a ≤ GKEK.gibbsDensity U ε x ∧ GKEK.gibbsDensity U ε x ≤ b)
    (hk : 0 < k) (w : ℝ → GKEK.Phase d → ℝ)
    (hpen : GKEK.IsPenalizedSolution U γ ε B k w) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hLip hU0 hConf
      γ hγ ε hε (Bᶜ.indicator 1) (fun _ => 0)
      (fun x => k * B.indicator 1 x) w := by
  classical
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator 1
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator 1 x
  have hfmeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hB.compl
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hB)
  have hκbound : EssentiallyBoundedOn volume Set.univ κ := by
    change MemLp κ ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hκmeas.aestronglyMeasurable k
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [κ, hx, abs_of_pos hk]
    · simp [κ, hx, hk.le]
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [κ, hx, hk.le]
    · simp [κ, hx]
  have hdata : ∀ T, 0 < T → GKEK.IsBoundedKineticCauchyData T f g κ := by
    intro T hT
    refine ⟨?_, ?_, hκbound, hκnonneg⟩
    · change MemLp f ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hfmeas.aestronglyMeasurable 1
      filter_upwards with x
      by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
    · change MemLp g ⊤ (volume.restrict (Set.Ioo 0 T ×ˢ Set.univ))
      apply memLp_top_of_bound measurable_const.aestronglyMeasurable 0
      exact ae_of_all _ (fun _ => by simp)
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, ‖w t x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hpen.bdd
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro t ht x
    rw [Real.norm_eq_abs]
    exact (hC t ht x).trans (le_max_left _ _)
  rcases hbound with ⟨C, hCnonneg, hC⟩
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hDivergence.1
  letI instPenaltyLimitGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
  have hmeasSlice (t : ℝ) : Measurable (fun x => w t x) := by
    exact hpen.meas.comp (measurable_const.prodMk measurable_id)
  have hSliceLp (t T : ℝ) (ht : t ∈ Set.Icc 0 T) :
      MemLp (w t) 2 (GKEK.gibbs U ε) := by
    apply MemLp.of_bound (hmeasSlice t).aestronglyMeasurable C
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hC t ht.1 x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun x : {x // x ∈ Set.univ} => f x.1)
    exact hfmeas.comp measurable_subtype_coe
  · change Measurable (fun x : {x // x ∈ Set.univ} => κ x.1)
    exact hκmeas.comp measurable_subtype_coe
  · change Measurable
      (fun z : {z // z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g z.1)
    exact measurable_const
  · exact hdata 1 (by norm_num) |>.1
  · exact hκbound
  · change EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g
    change MemLp g ⊤ (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))
    apply memLp_top_of_bound measurable_const.aestronglyMeasurable 0
    exact ae_of_all _ (fun _ => by simp)
  · exact hκnonneg
  · intro T hT
    letI instPenaltyLimitTimeFinite : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact measure_Ioo_lt_top
    letI instPenaltyLimitStripFinite : IsFiniteMeasure
        ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := inferInstance
    have hclosedBounded : EssentiallyBoundedOn volume
        (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry w) := by
      change MemLp (Function.uncurry w) ⊤
        (volume.restrict (Set.Icc 0 T ×ˢ Set.univ))
      apply memLp_top_of_bound hpen.meas.aestronglyMeasurable C
      filter_upwards
        [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
      exact hC z.1 hz.1.1 z.2
    have hgraph : GKEK.KineticCauchyGraphSpace U ε T w := by
      rcases hpen.grad with ⟨Gtime, hGmeas, hGenergy, hGweak⟩
      let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => Gtime z.1 z.2
      have hGmem := penaltyLimitGradientMemLp U ε T Gtime hGmeas
        (hGenergy T hT.le)
      have huStripMem : MemLp (Function.uncurry w) 2
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
        have hboundMeas : MeasurableSet
            {z : ℝ × GKEK.Phase d | ‖Function.uncurry w z‖ ≤ C} := by
          change MeasurableSet ((fun z : ℝ × GKEK.Phase d =>
            ‖Function.uncurry w z‖) ⁻¹' Set.Iic C)
          exact hpen.meas.norm measurableSet_Iic
        apply MemLp.of_bound hpen.meas.aestronglyMeasurable C
        rw [Measure.ae_prod_iff_ae_ae hboundMeas]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        filter_upwards [] with x
        exact hC t (le_of_lt ht.1) x
      have hweakGrad := penaltyLimitLocalMomentumGradient U ε T hε hLip hDivergence
        (Function.uncurry w) G hpen.meas hGmeas hGmem
        ⟨C, fun z hz => by
          simpa [Function.uncurry, Real.norm_eq_abs] using hC z.1 hz.1 z.2⟩
        (fun ψ hψ hψD => hGweak ψ hψ hψD)
      exact ⟨G, huStripMem, hGmem, hweakGrad⟩
    refine ⟨⟨hT, hdata T hT⟩, hclosedBounded, ?_, hgraph, ?_, ?_, ?_⟩
    · simpa [f] using hpen.init
    · intro t ht
      exact hSliceLp t T ht
    · intro t₀ ht₀
      exact (hpen.cont_L2 t₀ ht₀.1).mono_left
        (nhdsWithin_mono t₀ Icc_subset_Ici_self)
    · exact penaltyLimitFiniteStripWeak U γ ε k T B hT w hpen

private theorem penaltyLimitCylinderPhaseBound {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ z : ℝ × GKEK.Phase d) (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by
  have htime : |z.1 - z₀.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2.1]
  have hq : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    calc
      ‖z.2.q - z₀.2.q‖ =
          ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
            (z.1 - z₀.1) • z₀.2.p‖ := by congr 1; module
      _ ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
          ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hz.2.2.1.le
          (mul_le_mul_of_nonneg_right htime (norm_nonneg _))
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
    nlinarith [hqSq, hpSq, mul_nonneg hqnonneg hr.le]
  by_contra h
  have hlt : r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r < ‖z.2 - z₀.2‖ := lt_of_not_ge h
  have hsq : (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 < ‖z.2 - z₀.2‖ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hRpos (lt_trans hRpos hlt))]
  rw [hnormsq] at hsq
  exact (not_lt_of_ge hsum) hsq

private def penaltyLimitPhaseReflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.neg ℝ) (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem penaltyLimitPhaseReflectionLinIso_apply {d : ℕ}
    (x : GKEK.Phase d) : penaltyLimitPhaseReflectionLinIso d x =
      GKEK.Phase.mk (-x.q) x.p := by
  unfold penaltyLimitPhaseReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem penaltyLimitPhaseReflectionMeasurePreserving (d : ℕ) :
    MeasurePreserving (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p)
      volume volume := by
  have h := LinearIsometryEquiv.measurePreserving (penaltyLimitPhaseReflectionLinIso d)
  convert h using 1
  exact funext fun x => penaltyLimitPhaseReflectionLinIso_apply x

private theorem penaltyLimitMomentumPartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem penaltyLimitMomentumPartialSupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hzψ
  have hzero := penaltyLimitMomentumPartialZeroOutside ψ z i hzψ
  have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
    simpa [Function.mem_support] using hz
  exact hne hzero

private theorem penaltyLimitRestrictWeakGradient {d : ℕ}
    {O D : Set (ℝ × GKEK.Phase d)} (hO : IsOpen O) (hD : IsOpen D) (hDO : D ⊆ O)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn O u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hIBP⟩
  refine ⟨hD, hGmeas.mono_measure (Measure.restrict_mono_set volume hDO), ?_, ?_, ?_⟩
  · intro K hK hKD
    exact huLoc K hK (hKD.trans hDO)
  · intro K hK hKD
    exact hGLoc K hK (hKD.trans hDO)
  · intro ψ hψ hψsupport i
    have hOIBP := hIBP ψ hψ (hψsupport.trans hDO) i
    have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
    have hcomponent : ∀ z, GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i := by
      intro z
      unfold GKEK.spacetimeMomentumPartial GKEK.gradP
      change fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) =
        (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i
      symm
      calc
        _ = inner ℝ (gradient (fun p : GKEK.Pos d =>
              ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = _ := inner_gradient_left
    have hpartialSupport : tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆
        tsupport ψ := penaltyLimitMomentumPartialSupport ψ i
    have hleftSupport : tsupport
        (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) ⊆ D :=
      (tsupport_mul_subset_right.trans hpartialSupport).trans hψsupport
    have hrightSupport : tsupport (fun z => G z i * ψ z) ⊆ D :=
      tsupport_mul_subset_right.trans hψsupport
    have hleft : ∫ z in O, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hO.measurableSet hDO
      intro z hz
      have hnot : z ∉ Function.support
          (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) := by
        intro hz'
        exact hz.2 (hleftSupport (subset_tsupport _ (Function.mem_support.mp hz')))
      by_contra hne
      exact hnot (Function.mem_support.mpr hne)
    have hright : ∫ z in O, G z i * ψ z ∂volume =
        ∫ z in D, G z i * ψ z ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hO.measurableSet hDO
      intro z hz
      have hnot : z ∉ Function.support (fun z => G z i * ψ z) := by
        intro hz'
        exact hz.2 (hrightSupport (subset_tsupport _ (Function.mem_support.mp hz')))
      by_contra hne
      exact hnot (Function.mem_support.mpr hne)
    rw [hleft, hright] at hOIBP
    exact hOIBP

private theorem penaltyLimitRestrictOrdinaryEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (O D : Set (ℝ × GKEK.Phase d)) (hO : IsOpen O) (hD : IsOpen D)
    (hDO : D ⊆ O) (hLip : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' O)) U)
    (u s : ℝ × GKEK.Phase d → ℝ)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ O →
      GKEK.OrdinaryParabolicTestPairing .forward O U γ ε u ψ =
        ∫ z in O, s z * ψ z ∂(volume.prod volume)) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
        ∫ z in D, s z * ψ z ∂(volume.prod volume) := by
  classical
  intro ψ hψ hψD
  let A : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z
  obtain ⟨_, _, _, hAsupport, _⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
      U γ ε hγ hε O hO hLip .forward ψ hψ (hψD.trans hDO)
  have hproductSupport : tsupport (fun z => u z * A z) ⊆ D := by
    exact (tsupport_mul_subset_right.trans (by simpa [A] using hAsupport.trans hψD))
  have hsourceSupport : tsupport (fun z => s z * ψ z) ⊆ D :=
    tsupport_mul_subset_right.trans hψD
  have hproductZero : ∀ z ∉ D, u z * A z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport (fun w => u w * A w) := fun hm => hz (hproductSupport hm)
    have hnot : z ∉ Function.support (fun w => u w * A w) := by
      intro hm
      exact hz' (subset_tsupport _ (Function.mem_support.mp hm))
    by_contra hne
    exact hnot (Function.mem_support.mpr hne)
  have hsourceZero : ∀ z ∉ D, s z * ψ z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport (fun w => s w * ψ w) := fun hm => hz (hsourceSupport hm)
    have hnot : z ∉ Function.support (fun w => s w * ψ w) := by
      intro hm
      exact hz' (subset_tsupport _ (Function.mem_support.mp hm))
    by_contra hne
    exact hnot (Function.mem_support.mpr hne)
  have hproductIndicators : O.indicator (fun z => u z * A z) =
      D.indicator (fun z => u z * A z) := by
    funext z
    by_cases hz : z ∈ D
    · simp [hz, hDO hz]
    · simp [hz, hproductZero z hz]
  have hsourceIndicators : O.indicator (fun z => s z * ψ z) =
      D.indicator (fun z => s z * ψ z) := by
    funext z
    by_cases hz : z ∈ D
    · simp [hz, hDO hz]
    · simp [hz, hsourceZero z hz]
  have hEqO := hEq ψ hψ (hψD.trans hDO)
  change (∫ z in O, u z * A z ∂(volume.prod volume)) =
      ∫ z in O, s z * ψ z ∂(volume.prod volume) at hEqO
  have hproductIntegral : ∫ z in D, u z * A z ∂(volume.prod volume) =
      ∫ z in O, u z * A z ∂(volume.prod volume) := by
    rw [← integral_indicator hD.measurableSet, ← integral_indicator hO.measurableSet,
      hproductIndicators]
  have hsourceIntegral : ∫ z in O, s z * ψ z ∂(volume.prod volume) =
      ∫ z in D, s z * ψ z ∂(volume.prod volume) := by
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hD.measurableSet,
      hsourceIndicators]
  calc
    GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
        ∫ z in D, u z * A z ∂(volume.prod volume) := rfl
    _ = ∫ z in O, u z * A z ∂(volume.prod volume) := hproductIntegral
    _ = ∫ z in O, s z * ψ z ∂(volume.prod volume) := hEqO
    _ = ∫ z in D, s z * ψ z ∂(volume.prod volume) := hsourceIntegral

set_option linter.style.haveILetI false in
private theorem penaltyLimitLocallyIntegrableOfBounded {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → ℝ) (hfm : Measurable f) (C : ℝ)
    (hbound : ∀ z ∈ D, ‖f z‖ ≤ C) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instPenaltyLimitLocalFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hmem : MemLp f ⊤ (volume.restrict K) := by
    apply MeasureTheory.MemLp.of_bound hfm.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hbound z (hKD hz)
  exact hmem.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem penaltyLimitLocallyMemLpOfBounded {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (f : ℝ × GKEK.Phase d → ℝ)
    (hfm : Measurable f) (M : ℝ)
    (hbound : ∀ z ∈ D, ‖f z‖ ≤ M) :
    GKEK.LocallyMemLpOn volume D f := by
  intro K hK hKD
  letI instPenaltyLimitLocallyMemLpFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have htop : MemLp f ⊤ (volume.restrict K) := by
    apply memLp_top_of_bound hfm.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hbound z (hKD hz)
  exact htop.mono_exponent (by norm_num)

set_option linter.style.haveILetI false in
private theorem penaltyLimitZeroCauchySolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hLip hU0 hConf
      γ hγ ε hε (fun _ => 0) (fun _ => 0)
      (fun x => k * B.indicator 1 x) (fun _ _ => 0) := by
  classical
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator 1 x
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hB)
  have hκbound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    change MemLp κ ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hκmeas.aestronglyMeasurable k
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [κ, hx, abs_of_pos hk]
    · simp [κ, hx, hk.le]
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [κ, hx, hk.le]
    · simp [κ, hx]
  have hData : ∀ T, 0 < T → GKEK.IsBoundedKineticCauchyData T f g κ := by
    intro T hT
    refine ⟨?_, ?_, hκbound, hκnonneg⟩
    · change MemLp f ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      exact MemLp.zero
    · change MemLp g ⊤ (volume.restrict (Set.Ioo 0 T ×ˢ Set.univ))
      exact MemLp.zero
  refine ⟨?_, ?_, ?_, ?_, hκbound, ?_, hκnonneg, ?_⟩
  · change GKEK.MeasurableOnDomain Set.univ f
    exact measurable_const
  · change GKEK.MeasurableOnDomain Set.univ κ
    exact hκmeas.comp measurable_subtype_coe
  · change GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g
    exact measurable_const
  · change GKEK.EssentiallyBoundedOn volume Set.univ f
    change MemLp f ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    exact MemLp.zero
  · change GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g
    change MemLp g ⊤ (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))
    exact MemLp.zero
  · intro T hT
    let O : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun _ => 0
    have hgrad : GKEK.HasWeakMomentumGradientSpacetimeOn O
        (Function.uncurry (fun _ : ℝ => fun _ : GKEK.Phase d => (0 : ℝ))) G := by
      refine ⟨hO, measurable_const.aestronglyMeasurable, ?_, ?_, ?_⟩
      · intro K hK hKD
        exact MemLp.zero
      · intro K hK hKD
        exact MemLp.zero
      · intro ψ hψ hψD i
        simp [GKEK.spacetimeMomentumPartial, Function.uncurry, G]
    refine ⟨⟨hT, hData T hT⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change GKEK.EssentiallyBoundedOn volume
        (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (Function.uncurry (fun _ : ℝ => fun _ : GKEK.Phase d => (0 : ℝ)))
      change MemLp _ ⊤ (volume.restrict (Set.Icc 0 T ×ˢ Set.univ))
      exact MemLp.zero
    · exact Filter.Eventually.of_forall (fun _ => by simp)
    · refine ⟨G, ?_, ?_, hgrad⟩
      · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) 2 _
        exact MemLp.zero
      · exact MemLp.zero
    · intro t ht
      exact MemLp.zero
    · intro t₀ ht₀
      have hfun : (fun t => ∫ x, ((0 : ℝ) - 0) ^ 2 ∂GKEK.gibbs U ε) =
          fun _ : ℝ => (0 : ℝ) := by
        funext t
        simp
      rw [hfun]
      exact tendsto_const_nhds
    · intro ψ hψ
      simp

private theorem penaltyLimitVolumeAbsolutelyContinuousOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hd : 1 ≤ d) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    volume.restrict K ≪ GKEK.gibbs U ε := by
  classical
  obtain ⟨a, _, ha, _, hρ⟩ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 K hK
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hLip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρmeas : AEMeasurable
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) (volume.restrict K) := by
    exact (ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (hham.neg.div_const ε)).measurable)).aemeasurable
  have hρpos : ∀ᵐ x ∂(volume.restrict K),
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le ha (hρ x hx).1)).ne'
  have hAC := withDensity_absolutelyContinuous' hρmeas hρpos
  have hrestrict : (volume.restrict K).withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =
        (GKEK.gibbs U ε).restrict K := by
    simp only [GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hK.measurableSet]
  rw [hrestrict] at hAC
  exact hAC.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

private theorem penaltyLimitOpenCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hFp : Continuous Fp := by dsimp [Fp]; exact hp.sub continuous_const
  have htimeLow : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htimeHigh : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hFq) continuous_const
  have hpOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
    isOpen_lt (continuous_norm.comp hFp) continuous_const
  simpa [GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
    htimeLow.inter (htimeHigh.inter (hqOpen.inter hpOpen))

private theorem penaltyLimitWeakSubsolutionCongrAE {d : ℕ}
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (huv : u =ᵐ[volume.restrict D] v)
    (hv : GKEK.WeakSubsolutionWithGradient D A B S v G) :
    GKEK.WeakSubsolutionWithGradient D A B S u G := by
  rcases hv with ⟨hweak, hflux⟩
  rcases hweak with ⟨_, hGmeas, hvLoc, hGLoc, hIBP⟩
  have hgradient : GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
    refine ⟨hD, hGmeas, ?_, hGLoc, ?_⟩
    · intro K hK hKD
      have huvK := huv.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hKD))
      exact (memLp_congr_ae huvK).mpr (hvLoc K hK hKD)
    · intro ψ hψ hψD i
      have hIBP' := hIBP ψ hψ hψD i
      have hleft : ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards [huv] with z hz
        rw [hz]
      rw [hleft]
      exact hIBP'
  refine ⟨hgradient, ?_⟩
  intro ψ hψ hψD hψnonneg
  have hleft : -∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume =
      -∫ z in D, v z * GKEK.kineticTransport ψ z ∂volume := by
    congr 1
    apply integral_congr_ae
    filter_upwards [huv] with z hz
    rw [hz]
  rw [hleft]
  exact hflux ψ hψ hψD hψnonneg

set_option linter.style.haveILetI false in
/-- The nonnegative subsolution step in the proof of Proposition (prop:ek-penalty-limit). Each
positive-penalty evolution is a nonnegative local subsolution, and every nonnegative truncation has
its canonical square-integrable momentum gradient. -/
theorem penaltyLimitNonnegativeSubsolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ k, (hk : 0 < k) → ∀ r (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d),
      (hpos : GKEK.kineticCylinder r hr z₀ ⊆
        Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) →
      GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)
        (fun z => w ε k z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)) := by
  classical
  have _hlevel : GKEK.IsLevel U qa qb lam := hlevel
  have hd : 1 ≤ d := penaltyLimitPositiveDimension hU
  have hConf := penaltyLimitQuadraticConfinement hU
  have hdiv := GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
    hd U ε hε hU.lip hU.nonneg hConf
  have hTerminalMeas := penaltyLimitTerminalMeasurable U lam qb B hB
  intro k hk r hr z₀ hpos
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator 1 x
  let uRaw : ℝ × GKEK.Phase d → ℝ := Function.uncurry (w ε k)
  let Rphase : GKEK.Phase d → GKEK.Phase d := fun x => GKEK.Phase.mk (-x.q) x.p
  let R : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z => (z.1, Rphase z.2)
  let C : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr z₀
  let K : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let T : ℝ := z₀.1 + 1
  have hT : 0 < T := by
    have hz₀K : z₀ ∈ K := by
      dsimp [K, GKEK.kineticCylinder]
      refine ⟨by nlinarith [hr], le_rfl, ?_, ?_⟩
      · simp only [sub_self, zero_smul, norm_zero]
        exact pow_pos hr _
      · simp only [sub_self, norm_zero]
        exact hr
    have hz₀pos := (hpos hz₀K).1
    dsimp [T]
    exact lt_trans (Set.mem_Ioi.mp hz₀pos) (by norm_num)
  have hpen := hw k hk
  have hsol := penaltyLimitCauchySolution U γ ε k hγ hε hU.lip hU.nonneg hConf
    B hTerminalMeas hdiv hk (fun t x => w ε k t x) hpen
  have hsol0 := penaltyLimitZeroCauchySolution U hU.lip hU.nonneg hConf
    γ ε hγ hε k hk B hTerminalMeas
  have hcmp := (GKEK.Internal.Wells.cauchy_comparison hd .forward U
    hU.lip hU.nonneg hConf γ ε hγ hε).1
  have hnonnegGibbs : ∀ t, 0 ≤ t →
      (fun _ : GKEK.Phase d => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] (fun x => w ε k t x) := by
    intro t ht
    have h := hcmp (fun _ : GKEK.Phase d => 0) (Bᶜ.indicator 1)
      (fun _ : ℝ × GKEK.Phase d => 0) (fun _ : ℝ × GKEK.Phase d => 0) κ
      (fun _ _ => 0) (fun t x => w ε k t x)
      (Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ Bᶜ <;> simp [hx])
      (Filter.Eventually.of_forall fun z => le_rfl) hsol0 hsol t ht
    simpa using h
  have hRphaseCont : Continuous Rphase := by
    exact (penaltyLimitPhaseReflectionLinIso d).continuous.congr
      (fun x => (penaltyLimitPhaseReflectionLinIso_apply x).symm)
  have hRphaseCD : ContDiff ℝ ∞ Rphase := by
    have hEq : Rphase = penaltyLimitPhaseReflectionLinIso d := by
      funext x
      exact (penaltyLimitPhaseReflectionLinIso_apply x).symm
    rw [hEq]
    exact (penaltyLimitPhaseReflectionLinIso d).contDiff
  have hRcont : Continuous R := Continuous.prodMk continuous_fst
    (hRphaseCont.comp continuous_snd)
  have hRCD : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (z.1, Rphase z.2))
    exact contDiff_fst.prodMk (hRphaseCD.comp contDiff_snd)
  have hRinv : ∀ z, R (R z) = z := by
    intro z
    dsimp [R, Rphase]
    apply Prod.ext
    · rfl
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply]
  let Tset : Set ℝ := Set.Ioo 0 T
  let O : Set (ℝ × GKEK.Phase d) := Tset ×ˢ Set.univ
  have hOopen : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hCopen : IsOpen C := by
    dsimp [C]
    exact penaltyLimitOpenCylinder r hr z₀
  have hRimagePreimage : R '' C = R ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, hRinv y] using hy
    · intro hz
      exact ⟨R z, hz, hRinv z⟩
  let D : Set (ℝ × GKEK.Phase d) := R '' C
  let Dc : Set (ℝ × GKEK.Phase d) := R '' K
  have hDopen : IsOpen D := by
    dsimp [D]
    rw [hRimagePreimage]
    exact hCopen.preimage hRcont
  have hKmeas : MeasurableSet K := by
    simp only [K, GKEK.kineticCylinder, Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
          (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))
  have hCsubK : C ⊆ K := by
    intro z hz
    exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩
  have hKboxCompact : IsCompact
      (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall z₀.2
        (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  let Kbox : Set (ℝ × GKEK.Phase d) :=
    Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall z₀.2
      (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r)
  have hKbox : IsCompact Kbox := by simpa [Kbox] using hKboxCompact
  have hKsubsetBox : K ⊆ Kbox := by
    intro z hz
    refine ⟨⟨(hpos hz).1.le, ?_⟩, ?_⟩
    · dsimp [T]
      linarith [hz.2.1]
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact penaltyLimitCylinderPhaseBound r hr z₀ z hz
  let Kphase : Set (GKEK.Phase d) := Metric.closedBall z₀.2
    (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r)
  let Kref : Set (GKEK.Phase d) := Rphase '' Kphase
  have hKphaseCompact : IsCompact Kphase := isCompact_closedBall _ _
  have hKrefCompact : IsCompact Kref := hKphaseCompact.image hRphaseCont
  let uRef : ℝ × GKEK.Phase d → ℝ := fun z => uRaw (R z)
  have huRefMeas : Measurable uRef := by
    exact hpen.meas.comp (measurable_fst.prodMk (hRphaseCont.measurable.comp measurable_snd))
  obtain ⟨Cbound0, hCbound0⟩ := hpen.bdd
  let Cbound : ℝ := max Cbound0 0
  have hCbound : 0 ≤ Cbound := le_max_right _ _
  have hRawBound : ∀ z ∈ O, ‖uRaw z‖ ≤ Cbound := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact (hCbound0 z.1 (Set.mem_Ioo.mp hz.1).1.le z.2).trans (le_max_left _ _)
  have hRefBoundBox : ∀ᵐ z ∂volume.restrict Kbox, ‖uRef z‖ ≤ Cbound := by
    filter_upwards [ae_restrict_mem hKbox.measurableSet] with z hz
    rw [Real.norm_eq_abs]
    have ht : 0 ≤ (R z).1 := (Set.mem_Icc.mp hz.1).1
    exact (hCbound0 (R z).1 ht (R z).2).trans (le_max_left _ _)
  letI instPenaltyLimitCylinderFinite : IsFiniteMeasure (volume.restrict Kbox) :=
    ⟨by simpa using hKbox.measure_lt_top⟩
  have hRefTopBox : MemLp uRef ⊤ (volume.restrict Kbox) :=
    memLp_top_of_bound huRefMeas.aestronglyMeasurable Cbound hRefBoundBox
  have huBound : GKEK.EssentiallyBoundedOn volume K uRef := by
    change MemLp uRef ⊤ (volume.restrict K)
    exact hRefTopBox.mono_measure (Measure.restrict_mono_set volume hKsubsetBox)
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hTerminalMeas)
  let hsRaw : ℝ × GKEK.Phase d → ℝ := fun z => -κ z.2 * uRaw z
  have huRawMeas : Measurable uRaw := by
    change Measurable (Function.uncurry (w ε k))
    exact hpen.meas
  have hsRawMeas : Measurable hsRaw := by
    change Measurable (fun z => -κ z.2 * uRaw z)
    exact (hκmeas.comp measurable_snd).neg.mul huRawMeas
  have hκboundPoint : ∀ x, |κ x| ≤ k := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, abs_of_pos hk]
    · simp [κ, hx, hk.le]
  have hsRawBound : ∀ z ∈ O, ‖hsRaw z‖ ≤ k * Cbound := by
    intro z hz
    change |(-κ z.2) * uRaw z| ≤ k * Cbound
    rw [abs_mul, abs_neg]
    calc
      |κ z.2| * |uRaw z| ≤ k * |uRaw z| :=
        mul_le_mul_of_nonneg_right (hκboundPoint z.2) (abs_nonneg _)
      _ ≤ k * Cbound :=
        mul_le_mul_of_nonneg_left (hRawBound z hz) hk.le
  have hU0 : ∀ q, 0 ≤ U q := hU.nonneg
  let f₀ : GKEK.Phase d → ℝ := Bᶜ.indicator 1
  let g₀ : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  have hsolStripData : ∀ S, 0 < S → GKEK.IsKineticCauchySolution .forward
      U γ ε S f₀ g₀ κ (fun t x => w ε k t x) := by
    rcases hsol with ⟨_, _, _, _, _, _, _, hstrips⟩
    exact hstrips
  have hsolT := hsolStripData T hT
  rcases hsolT.graph with ⟨G, huGibbs, hGgibbs, hGweak⟩
  have hpairO := GKEK.Internal.Cauchy.kineticLocalChainRuleOrdinaryInteriorEquation
    U γ ε T hγ hε hT hU.lip hU.nonneg hConf f₀ g₀ κ
    (fun t x => w ε k t x) hsolT.data.2 hsolT.weak hsolT.bounded
  have hρlower := hdiv.2 Kref hKrefCompact
  obtain ⟨m, _, hm, _, hρK⟩ := hρlower
  have hGslab := GKEK.Internal.Cauchy.lionsForcePairingGibbsSlabLp
    U ε T m hε hU.lip hm Kref hKrefCompact.measurableSet
    (fun x hx => (hρK x hx).1) G hGgibbs
  have hproductMeasure : (volume.restrict Tset).prod (volume.restrict Kref) =
      volume.restrict (Tset ×ˢ Kref) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hGbox : MemLp G 2 (volume.restrict (Tset ×ˢ Kref)) := by
    rw [← hproductMeasure]
    exact hGslab.1
  have hDbox : D ⊆ Tset ×ˢ Kref := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨⟨(hpos (hCsubK hy)).1, ?_⟩, ?_⟩
    · dsimp [T, Tset]
      linarith [hy.2.1]
    · refine ⟨y.2, ?_, rfl⟩
      have hyK : y ∈ K := hCsubK hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact penaltyLimitCylinderPhaseBound r hr z₀ y hyK
  have hGmemD : MemLp G 2 (volume.restrict D) :=
    hGbox.mono_measure (Measure.restrict_mono_set volume hDbox)
  have hDcbox : Dc ⊆ Tset ×ˢ Kref := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨⟨(hpos hy).1, ?_⟩, ?_⟩
    · dsimp [T, Tset]
      linarith [hy.2.1]
    · refine ⟨y.2, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact penaltyLimitCylinderPhaseBound r hr z₀ y hy
  have hGmemDc : MemLp G 2 (volume.restrict Dc) :=
    hGbox.mono_measure (Measure.restrict_mono_set volume hDcbox)
  have hphaseMP := penaltyLimitPhaseReflectionMeasurePreserving d
  have hRprod : MeasurePreserving R (volume.prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun z : ℝ × GKEK.Phase d => (z.1, Rphase z.2))
      (volume.prod volume) (volume.prod volume)
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod hphaseMP
  have hRpres : MeasurePreserving R volume volume := by
    convert hRprod using 1
  let Requiv : (ℝ × GKEK.Phase d) ≃ᵐ (ℝ × GKEK.Phase d) :=
    MeasurableEquiv.ofInvolutive R hRinv hRcont.measurable
  have hRrestrict := hRpres.restrict_preimage_emb Requiv.measurableEmbedding Dc
  have hRpreDc : R ⁻¹' Dc = K := by
    dsimp [Dc]
    ext z
    constructor
    · intro hz
      rcases hz with ⟨y, hy, hzy⟩
      have : z = y := by
        have hinj : Function.Injective R := Function.LeftInverse.injective hRinv
        exact hinj (by simpa using hzy.symm)
      simpa [this] using hy
    · intro hz
      exact ⟨z, hz, rfl⟩
  rw [hRpreDc] at hRrestrict
  have hGref : MemLp (fun z => G (R z)) 2 (volume.restrict K) :=
    hGmemDc.comp_measurePreserving hRrestrict
  have hRimageD : R '' D = C := by
    dsimp [D]
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [hRinv] using hx
    · intro hz
      exact ⟨R z, ⟨z, hz, rfl⟩, hRinv z⟩
  have hDorigO : D ⊆ O := by
    intro z hz
    exact ⟨(hDbox hz).1, Set.mem_univ _⟩
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hU.lip
  have hLipO : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' O)) U :=
    hLipAll.mono (Set.subset_univ _)
  have hLipD : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U :=
    hLipO.mono (by
      intro q hq
      rcases hq with ⟨x, hx, rfl⟩
      rcases hx with ⟨z, hz, rfl⟩
      exact ⟨z.2, ⟨z, hDorigO hz, rfl⟩, rfl⟩)
  have hUlocD : LocallyIntegrableOn uRaw D volume :=
    penaltyLimitLocallyIntegrableOfBounded hDopen uRaw hpen.meas Cbound
      (fun z hz => hRawBound z (hDorigO hz))
  have hsourceLocD : LocallyIntegrableOn hsRaw D volume :=
    penaltyLimitLocallyIntegrableOfBounded hDopen hsRaw hsRawMeas (k * Cbound)
      (fun z hz => hsRawBound z (hDorigO hz))
  have hpairO' : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ O →
      GKEK.OrdinaryParabolicTestPairing .forward O U γ ε uRaw ψ =
        ∫ z in O, hsRaw z * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψsupport
    simpa [O, Tset, hsRaw, g₀, uRaw, Function.uncurry,
      mul_comm, mul_left_comm, mul_assoc] using
      hpairO ψ hψ (by simpa [O, Tset] using hψsupport)
  have hpairD := penaltyLimitRestrictOrdinaryEquation U γ ε hγ hε O D hOopen
    hDopen hDorigO hLipO uRaw hsRaw hpairO'
  let Rhomeo : (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
    Homeomorph.prodCongr (Homeomorph.refl ℝ)
      (penaltyLimitPhaseReflectionLinIso d).toHomeomorph
  have hRhomeo : (fun z : ℝ × GKEK.Phase d => Rhomeo z) = R := by
    funext z
    apply Prod.ext rfl
    exact penaltyLimitPhaseReflectionLinIso_apply z.2
  have hψC : ∀ (ψ : ℝ × GKEK.Phase d → ℝ),
      tsupport ψ ⊆ R '' D → tsupport ψ ⊆ C := by
    intro ψ hψ
    simpa [hRimageD] using hψ
  have hpairInput : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ R '' D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε uRaw
        (fun z => ψ (R z)) =
      ∫ z in D, hsRaw z * ψ (R z) ∂(volume.prod volume) := by
    intro ψ hψ hψsupport
    have hψcomp : GKEK.IsSmoothCompactTimePhaseTest (fun z => ψ (R z)) := by
      have hcompEq : (fun z => ψ (R z)) = fun z => ψ (Rhomeo z) := by
        funext z
        exact congrArg ψ (congrFun hRhomeo z).symm
      refine ⟨hψ.1.comp hRCD, ?_⟩
      rw [hcompEq]
      exact hψ.2.comp_homeomorph Rhomeo
    have hcompSupport : tsupport (fun z => ψ (R z)) ⊆ D := by
      calc
        tsupport (fun z => ψ (R z)) ⊆ R ⁻¹' tsupport ψ :=
          tsupport_comp_subset_preimage ψ hRcont
        _ ⊆ D := by
          intro z hz
          have hzC := hψC ψ hψsupport hz
          exact ⟨R z, hzC, hRinv z⟩
    exact hpairD (fun z => ψ (R z)) hψcomp hcompSupport
  have hOperator := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  have hconv := hOperator.2.2.2.2.2.1 D hDopen hLipD uRaw hsRaw G
    hUlocD hsourceLocD (penaltyLimitRestrictWeakGradient hOopen hDopen hDorigO
      uRaw G hGweak)
  have hKineticEq : GKEK.KineticLocalWeakEquation C γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => hsRaw (R z)) (fun z => uRaw (R z)) (fun z => G (R z)) := by
    have hRawEq := hconv.1.mp hpairInput
    rw [hRimageD] at hRawEq
    simpa [R] using hRawEq
  let Bfield : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -gradient U (-z.2.q) - γ • z.2.p
  have hLipQuniv : LocallyLipschitzOn
      (GKEK.Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d))) U :=
    hLipAll.mono (Set.subset_univ _)
  have hBbox := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
    (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hLipQuniv
  have hBbound : GKEK.EssentiallyBoundedVectorOn volume K Bfield := by
    have hBcompact := hBbox.1 Kbox hKbox (by
      intro z hz
      exact ⟨R z, Set.mem_univ _, hRinv z⟩)
    have hBcompact' : GKEK.EssentiallyBoundedVectorOn volume Kbox Bfield := by
      simpa [Bfield] using hBcompact
    exact hBcompact'.mono_measure
      (Measure.restrict_mono_set volume hKsubsetBox)
  have hNonnegSlice : ∀ t, t ∈ Tset →
      ∀ᵐ x ∂(volume.restrict Kphase), 0 ≤ uRaw (t, Rphase x) := by
    intro t ht
    have hae := (penaltyLimitVolumeAbsolutelyContinuousOnCompact U ε hε hd
      hU.lip hU.nonneg hConf Kref hKrefCompact).ae_le
        (hnonnegGibbs t (le_of_lt ht.1))
    have haeGlobal : ∀ᵐ x ∂volume, x ∈ Kref → 0 ≤ uRaw (t, x) :=
      (ae_restrict_iff' hKrefCompact.measurableSet).1 hae
    have haeRef := hphaseMP.quasiMeasurePreserving.ae haeGlobal
    have haeRefK : ∀ᵐ x ∂(volume.restrict Kphase),
        Rphase x ∈ Kref → 0 ≤ uRaw (t, Rphase x) :=
      haeRef.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [haeRefK, ae_restrict_mem hKphaseCompact.measurableSet] with x hx hxK
    exact hx ⟨x, hxK, rfl⟩
  have huRefNonnegMeas : MeasurableSet {z : ℝ × GKEK.Phase d | 0 ≤ uRef z} := by
    change MeasurableSet (uRef ⁻¹' Set.Ici 0)
    exact measurableSet_Ici.preimage huRefMeas
  have huRefNonnegBox : ∀ᵐ z ∂((volume.restrict Tset).prod
      (volume.restrict Kphase)), 0 ≤ uRef z := by
    rw [Measure.ae_prod_iff_ae_ae huRefNonnegMeas]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hNonnegSlice t ht
  have htimePhaseBox : K ⊆ Tset ×ˢ Kphase := by
    intro z hz
    refine ⟨⟨(hpos hz).1, ?_⟩, ?_⟩
    · dsimp [T, Tset]
      linarith [hz.2.1]
    · change z.2 ∈ Metric.closedBall z₀.2
        (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r)
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact penaltyLimitCylinderPhaseBound r hr z₀ z hz
  have htimePhaseMeasure : (volume.restrict Tset).prod (volume.restrict Kphase) =
      volume.restrict (Tset ×ˢ Kphase) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have huRefNonneg : ∀ᵐ z ∂volume.restrict K, 0 ≤ uRef z := by
    have hbox : ∀ᵐ z ∂volume.restrict (Tset ×ˢ Kphase), 0 ≤ uRef z := by
      rw [← htimePhaseMeasure]
      exact huRefNonnegBox
    exact (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume htimePhaseBox)).ae_le hbox
  have huBoundC : GKEK.EssentiallyBoundedOn volume K uRef := huBound
  have hGboundC : MemLp (fun z => G (R z)) 2 (volume.restrict K) := hGref
  have hUlocTrunc : LocallyLipschitzOn
      (GKEK.projQ (Rphase '' Prod.snd '' C)) U :=
    hLipAll.mono (Set.subset_univ _)
  have htruncAdapter := GKEK.Internal.Cauchy.kineticLocalEstimatesAdmissibleTruncations
    r hr z₀ U γ ε hγ hε .forward Bfield rfl hUlocTrunc hBbound
  let cRef : ℝ × GKEK.Phase d → ℝ := fun z => κ (R z).2
  have hcRefMeas : Measurable cRef :=
    hκmeas.comp (measurable_snd.comp hRcont.measurable)
  have hcRefBound : GKEK.EssentiallyBoundedOn volume K cRef := by
    change MemLp cRef ⊤ (volume.restrict K)
    apply memLp_top_of_bound hcRefMeas.aestronglyMeasurable k
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    rw [Real.norm_eq_abs]
    exact hκboundPoint (R z).2
  have hcRefNonneg : ∀ᵐ z ∂volume.restrict K, 0 ≤ cRef z := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    dsimp [cRef, κ]
    by_cases hBz : (R z).2 ∈ B
    · simp [hBz, hk.le]
    · simp [hBz]
  have hKineticEq' : GKEK.KineticLocalWeakEquation C γ ε Bfield
      (fun z => -cRef z * uRef z) uRef (fun z => G (R z)) := by
    simpa [cRef, uRef, hsRaw, κ] using hKineticEq
  have htruncs := htruncAdapter.1 cRef uRef (fun z => G (R z)) hKineticEq'
    hcRefBound hcRefNonneg huRefNonneg huBoundC hGboundC
  obtain ⟨⟨G₀, hG₀weak, hG₀mem, _⟩, htruncsC⟩ := htruncs
  have huRefNonnegC : ∀ᵐ z ∂volume.restrict C, 0 ≤ uRef z :=
    (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hCsubK)).ae_le huRefNonneg
  have hmaxEq : uRef =ᵐ[volume.restrict C] (fun z => max (uRef z) 0) := by
    filter_upwards [huRefNonnegC] with z hz
    simp [max_eq_left hz]
  have hbaseWeak := penaltyLimitWeakSubsolutionCongrAE hCopen
    (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bfield
    (fun _ => 0) uRef (fun z => max (uRef z) 0) G₀ hmaxEq hG₀weak
  refine ⟨huRefNonneg, G₀, hbaseWeak, huBoundC, hG₀mem, hBbound, ?_⟩
  intro C₀ hC₀
  obtain ⟨GC, hGCweak, hGCmem, _⟩ := htruncsC C₀ hC₀
  exact ⟨GC, hGCweak, hGCmem⟩

end GKEK.Internal.Assembly

end
