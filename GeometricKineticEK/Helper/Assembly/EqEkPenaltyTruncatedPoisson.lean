/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp
public import GeometricKineticEK.Helper.Wells.EqCauchyTimeIntegral
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution

/-! # Finite-penalty truncated Poisson equation -/

@[expose] public section

open GKEK Set MeasureTheory Filter Topology
open GKEK.Internal.Cauchy
open scoped ENNReal NNReal ContDiff Laplacian

namespace GKEK.Internal.Assembly

private theorem finiteMassAndBounds {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) (ε : ℝ) (hε : 0 < ε) :
    IsFiniteMeasure (gibbs U ε) ∧
      ∀ K : Set (Phase d), IsCompact K → ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ x ∈ K, a ≤ gibbsDensity U ε x ∧ gibbsDensity U ε x ≤ b := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (by
    intro hd
    subst d
    exact hU.ne (Subsingleton.elim qa qb))
  obtain ⟨c, hc, C, hC⟩ := hU.coercive
  have hConf : QuadraticallyConfined U :=
    ⟨c, max C 0, hc, le_max_right _ _, fun q =>
      (sub_le_sub_left (le_max_left C 0) _).trans (hC q)⟩
  obtain ⟨hfin, hlocal⟩ := kineticDivergenceFiniteWeight hd U ε hε hU.lip hU.nonneg hConf
  exact ⟨⟨hfin⟩, hlocal⟩

private theorem boundedStripWeighted {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) (γ ε T k : ℝ) (hε : 0 < ε)
    (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w)
    (hT : 0 < T) :
    MemLp (Function.uncurry w) 2
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) ∧
    MemLp (Function.uncurry (Classical.choose hw.grad)) 2
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by
  let _ := (finiteMassAndBounds U qa qb hU ε hε).1
  let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod (gibbs U ε)
  obtain ⟨C, hC⟩ := hw.bdd
  have hG := Classical.choose_spec hw.grad
  refine ⟨?_, ?_⟩
  · apply MemLp.of_bound hw.meas.aestronglyMeasurable C
    have ha : ∀ᵐ z : ℝ × Phase d ∂μ,
        z ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d)) := by
      rw [show μ = (volume.prod (gibbs U ε)).restrict
          (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))) by
        simpa only [Measure.restrict_univ] using
          (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := gibbs U ε)
            (Ioo (0 : ℝ) T) univ)]
      exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
    filter_upwards [ha] with z hz
    change ‖w z.1 z.2‖ ≤ C
    exact le_trans (le_of_eq (Real.norm_eq_abs _)) (hC z.1 hz.1.1.le z.2)
  · have hm : AEStronglyMeasurable (Function.uncurry (Classical.choose hw.grad)) μ :=
      hG.1.aestronglyMeasurable
    rw [memLp_iff]
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm).mpr
    have hM : AEMeasurable
        (fun z : ℝ × Phase d => ‖Classical.choose hw.grad z.1 z.2‖ₑ ^ (2 : ℕ)) μ :=
      (hG.1.eNorm.pow_const 2).aemeasurable
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    change (∫⁻ z : ℝ × Phase d,
      ‖Classical.choose hw.grad z.1 z.2‖ₑ ^ (2 : ℕ) ∂μ) < ⊤
    rw [lintegral_prod _ hM]
    have hle : volume.restrict (Ioo (0 : ℝ) T) ≤ volume.restrict (Icc (0 : ℝ) T) :=
      Measure.restrict_mono Ioo_subset_Icc_self le_rfl
    exact (lintegral_mono' hle le_rfl).trans_lt (hG.2.1 T hT.le)

private theorem gibbsDensityMeasurable {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) (ε : ℝ) :
    Measurable (fun x : Phase d => ENNReal.ofReal (gibbsDensity U ε x)) := by
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hh : Continuous (ham U) := by
    unfold ham
    exact (hU.lip.continuous.comp hq).add ((hp.norm.pow 2).div_const 2)
  exact (Real.continuous_exp.comp (hh.neg.div_const ε)).measurable.ennreal_ofReal

private theorem stripLocalLpOfWeighted {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) (ε T : ℝ) (hε : 0 < ε)
    (G : ℝ × Phase d → Pos d)
    (hG : MemLp G (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (gibbs U ε))) :
    LocallyMemLpOn volume (Ioo 0 T ×ˢ (univ : Set (Phase d))) G := by
  intro K hK hKD
  obtain ⟨a, b, ha, _, hρ⟩ := (finiteMassAndBounds U qa qb hU ε hε).2
    (Prod.snd '' K) (hK.image continuous_snd)
  let D := Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))
  let ρ := fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hprod : (volume.restrict (Ioo 0 T)).prod (gibbs U ε) =
      (volume.restrict D).withDensity ρ := by
    change (volume.restrict (Ioo 0 T)).prod
      (volume.withDensity fun x => ENNReal.ofReal (gibbsDensity U ε x)) =
        (volume.restrict D).withDensity ρ
    rw [prod_withDensity_right (gibbsDensityMeasurable U qa qb hU ε)]
    congr 1
    change (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ univ)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hsmall : (volume.restrict K).withDensity (fun _ => ENNReal.ofReal a) ≤
      (volume.restrict K).withDensity ρ := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hρ z.2 ⟨z, hz, rfl⟩).1
  have hlarge : (volume.restrict K).withDensity ρ ≤ (volume.restrict D).withDensity ρ := by
    refine Measure.le_iff.mpr (fun s hs => ?_)
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono subset_rfl
      (Measure.restrict_mono hKD le_rfl)) le_rfl
  rw [hprod] at hG
  rw [withDensity_const] at hsmall
  have hweighted := hG.mono_measure (hsmall.trans hlarge)
  have hne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hinv : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne
  have hunweighted := hweighted.smul_measure hinv
  rwa [smul_smul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] at hunweighted

private noncomputable def cutoffBefore {d : ℕ} (T : ℝ) (ψ : ℝ × Phase d → ℝ) : ℝ × Phase d → ℝ :=
  fun z => if z.1 < T then ψ z else 0

private theorem cutoffBefore_isTest {d : ℕ} (T : ℝ) (ψ : ℝ × Phase d → ℝ)
    (hψ : IsTest ψ) (hT : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (Phase d)))) :
    IsTest (cutoffBefore T ψ) := by
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 < T
    · have hev : ∀ᶠ y in 𝓝 z, y.1 < T :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hz
      apply hψ.1.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hev] with y hy
      simp [cutoffBefore, hy]
    · by_cases hgt : T < z.1
      · have hev : ∀ᶠ y in 𝓝 z, T < y.1 :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hgt
        have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ × Phase d => (0 : ℝ)) z := contDiffAt_const
        apply hconst.congr_of_eventuallyEq
        filter_upwards [hev] with y hy
        change (if y.1 < T then ψ y else 0) = 0
        rw [ite_eq_right (not_lt_of_gt hy)]
      · have hEq : z.1 = T := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hz)
        have hzsupport : z ∉ tsupport ψ := by
          intro hmem
          exact (Set.disjoint_left.mp hT hmem ⟨hEq, Set.mem_univ _⟩)
        have hev := (notMem_tsupport_iff_eventuallyEq.mp hzsupport)
        have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ × Phase d => (0 : ℝ)) z := contDiffAt_const
        apply hconst.congr_of_eventuallyEq
        filter_upwards [hev] with y hy
        change (if y.1 < T then ψ y else 0) = 0
        by_cases hlt : y.1 < T
        · rw [ite_eq_left hlt]
          simpa using hy
        · rw [ite_eq_right hlt]
  · apply hψ.2.mono
    intro z hz
    simp only [Function.mem_support] at hz ⊢
    by_cases ht : z.1 < T
    · simpa [cutoffBefore, ht] using hz
    · simp [cutoffBefore, ht] at hz

private theorem cutoffBefore_time_lt_operators {d : ℕ} (T : ℝ)
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z.1 < T) :
    dT (cutoffBefore T ψ) z = dT ψ z ∧
      gradQ (cutoffBefore T ψ) z = gradQ ψ z ∧
      gradP (cutoffBefore T ψ) z = gradP ψ z ∧
      lapP (cutoffBefore T ψ) z = lapP ψ z := by
  have hloc : cutoffBefore T ψ =ᶠ[𝓝 z] ψ := by
    have ht := (isOpen_lt continuous_fst continuous_const).mem_nhds
      (show z ∈ {y : ℝ × Phase d | y.1 < T} from hz)
    filter_upwards [ht] with y hy
    simp [cutoffBefore, hy]
  have htime : (fun t => cutoffBefore T ψ (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => ψ (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    have hc' : Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) := hc.tendsto
    simpa only [Function.comp_def] using hloc.comp_tendsto hc'
  have hq : (fun q => cutoffBefore T ψ (z.1, Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => ψ (z.1, Phase.mk q z.2.p)) := by
    have hpairs : ContinuousAt (fun q : Pos d => (q, z.2.p)) z.2.q :=
      continuousAt_id.prodMk continuousAt_const
    have hphase : Continuous ((WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm) :=
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm.continuous
    have hc : ContinuousAt (fun q : Pos d => (z.1, Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q : Pos d =>
        (z.1, (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm (q, z.2.p))) z.2.q
      exact (continuousAt_const.prodMk (hphase.continuousAt.comp hpairs))
    simpa only [Function.comp_def] using hloc.comp_tendsto hc.tendsto
  have hp : (fun p => cutoffBefore T ψ (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => ψ (z.1, Phase.mk z.2.q p)) := by
    have hpairs : ContinuousAt (fun p : Pos d => (z.2.q, p)) z.2.p :=
      continuousAt_const.prodMk continuousAt_id
    have hphase : Continuous ((WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm) :=
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm.continuous
    have hc : ContinuousAt (fun p : Pos d => (z.1, Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p : Pos d =>
        (z.1, (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm (z.2.q, p))) z.2.p
      exact (continuousAt_const.prodMk (hphase.continuousAt.comp hpairs))
    simpa only [Function.comp_def] using hloc.comp_tendsto hc.tendsto
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [dT] using htime.deriv_eq
  · simpa only [gradQ] using hq.gradient_eq
  · simpa only [gradP] using hp.gradient_eq
  · change Δ (fun p => cutoffBefore T ψ (z.1, Phase.mk z.2.q p)) z.2.p =
      Δ (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hiter := (hp.iteratedFDeriv ℝ 2).self_of_nhds
    simp only [hiter]

private theorem cutoffBefore_time_ge_zero_locally {d : ℕ} (T : ℝ)
    (ψ : ℝ × Phase d → ℝ) (hT : Disjoint (tsupport ψ)
      ({T} ×ˢ (Set.univ : Set (Phase d)))) (z : ℝ × Phase d)
    (hz : T ≤ z.1) : cutoffBefore T ψ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
  rcases lt_or_eq_of_le hz with hgt | heq
  · have ht := (isOpen_lt continuous_const continuous_fst).mem_nhds
      (show z ∈ {y : ℝ × Phase d | T < y.1} from hgt)
    filter_upwards [ht] with y hy
    simp [cutoffBefore, not_lt_of_gt hy]
  · have hnot : z ∉ tsupport ψ := by
      intro hzmem
      exact (Set.disjoint_left.mp hT hzmem ⟨heq.symm, Set.mem_univ _⟩)
    have hev := (notMem_tsupport_iff_eventuallyEq.mp hnot)
    filter_upwards [hev] with y hy
    by_cases hlt : y.1 < T
    · simp [cutoffBefore, hlt, hy]
    · simp [cutoffBefore, hlt]

private theorem cutoffBefore_time_ge_operators_zero {d : ℕ} (T : ℝ)
    (ψ : ℝ × Phase d → ℝ) (hT : Disjoint (tsupport ψ)
      ({T} ×ˢ (Set.univ : Set (Phase d)))) (z : ℝ × Phase d)
    (hz : T ≤ z.1) :
    dT (cutoffBefore T ψ) z = 0 ∧ gradQ (cutoffBefore T ψ) z = 0 ∧
      gradP (cutoffBefore T ψ) z = 0 ∧ lapP (cutoffBefore T ψ) z = 0 := by
  have hloc := cutoffBefore_time_ge_zero_locally T ψ hT z hz
  have htime : (fun t => cutoffBefore T ψ (t, z.2)) =ᶠ[𝓝 z.1]
      (fun _ => (0 : ℝ)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    simpa only [Function.comp_def] using hloc.comp_tendsto hc.tendsto
  have hq : (fun q => cutoffBefore T ψ (z.1, Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun _ => (0 : ℝ)) := by
    have hpairs : ContinuousAt (fun q : Pos d => (q, z.2.p)) z.2.q :=
      continuousAt_id.prodMk continuousAt_const
    have hphase : Continuous ((WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm) :=
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm.continuous
    have hc : ContinuousAt (fun q : Pos d => (z.1, Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q : Pos d =>
        (z.1, (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm (q, z.2.p))) z.2.q
      exact (continuousAt_const.prodMk (hphase.continuousAt.comp hpairs))
    simpa only [Function.comp_def] using hloc.comp_tendsto hc.tendsto
  have hp : (fun p => cutoffBefore T ψ (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun _ => (0 : ℝ)) := by
    have hpairs : ContinuousAt (fun p : Pos d => (z.2.q, p)) z.2.p :=
      continuousAt_const.prodMk continuousAt_id
    have hphase : Continuous ((WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm) :=
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm.continuous
    have hc : ContinuousAt (fun p : Pos d => (z.1, Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p : Pos d =>
        (z.1, (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm (z.2.q, p))) z.2.p
      exact (continuousAt_const.prodMk (hphase.continuousAt.comp hpairs))
    simpa only [Function.comp_def] using hloc.comp_tendsto hc.tendsto
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [dT] using htime.deriv_eq
  · simpa [gradQ, gradient] using hq.gradient_eq
  · simpa [gradP, gradient] using hp.gradient_eq
  · change Δ (fun p => cutoffBefore T ψ (z.1, Phase.mk z.2.q p)) z.2.p = 0
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hiter := (hp.iteratedFDeriv ℝ 2).self_of_nhds
    change ∑ i : Fin (Module.finrank ℝ (Pos d)),
      iteratedFDeriv ℝ 2 (fun p => cutoffBefore T ψ (z.1, Phase.mk z.2.q p)) z.2.p
        ![(stdOrthonormalBasis ℝ (Pos d)) i, (stdOrthonormalBasis ℝ (Pos d)) i] = 0
    rw [hiter]
    simp

private theorem cutoffBefore_forwardTestTerm {d : ℕ} (U : Pos d → ℝ)
    (γ ε T : ℝ) (κ : Phase d → ℝ) (ψ : ℝ × Phase d → ℝ)
    (hT : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (Phase d))))
    (z : ℝ × Phase d) :
    -dT (cutoffBefore T ψ) z -
        gibbsAdjointTestOperator .forward U γ ε (cutoffBefore T ψ) z +
        κ z.2 * cutoffBefore T ψ z =
      if z.1 < T then
        -dT ψ z - gibbsAdjointTestOperator .forward U γ ε ψ z + κ z.2 * ψ z
      else 0 := by
  by_cases hlt : z.1 < T
  · obtain ⟨ht, hq, hp, hl⟩ := cutoffBefore_time_lt_operators T ψ z hlt
    simp [gibbsAdjointTestOperator, adjOp, cutoffBefore, hlt, ht, hq, hp, hl]
  · have hge : T ≤ z.1 := le_of_not_gt hlt
    obtain ⟨ht, hq, hp, hl⟩ := cutoffBefore_time_ge_operators_zero T ψ hT z hge
    simp [gibbsAdjointTestOperator, adjOp, cutoffBefore, hlt, ht, hq, hp, hl]

private theorem spacetimePartial_eq_gradP {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (i : Fin d) (z : ℝ × Phase d) :
    spacetimeMomentumPartial ψ i z = gradP ψ z i := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have h := inner_gradient_left (f := f) (x := z.2.p)
    (y := EuclideanSpace.single i (1 : ℝ))
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = gradient f z.2.p i
  calc
    fderiv ℝ f z.2.p (EuclideanSpace.single i 1) =
        inner ℝ (gradient f z.2.p) (EuclideanSpace.single i 1) := h.symm
    _ = gradient f z.2.p i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem gradP_eq_zero_of_notMem_tsupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport ψ) : gradP ψ z = 0 := by
  have hev := (notMem_tsupport_iff_eventuallyEq.mp hz)
  have hpairs : ContinuousAt (fun p : Pos d => (z.2.q, p)) z.2.p :=
    continuousAt_const.prodMk continuousAt_id
  have hphase : Continuous ((WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm) :=
    (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm.continuous
  have hc : ContinuousAt (fun p : Pos d => (z.1, Phase.mk z.2.q p)) z.2.p := by
    change ContinuousAt (fun p : Pos d =>
      (z.1, (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm (z.2.q, p))) z.2.p
    exact continuousAt_const.prodMk (hphase.continuousAt.comp hpairs)
  have hp : (fun p => ψ (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun _ => (0 : ℝ)) := by
    have hcomp := hev.comp_tendsto hc.tendsto
    change (fun p => ψ (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun _ => (0 : ℝ))
    exact hcomp
  rw [gradP, hp.gradient_eq]
  simp [gradient]

private theorem spacetimePartial_eq_fderiv {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) (z : ℝ × Phase d) :
    spacetimeMomentumPartial ψ i z =
      fderiv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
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
  have hpath (t : ℝ) : z + t • direction =
      (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [direction, Phase.mk, Phase.q, Phase.p, e,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  calc
    spacetimeMomentumPartial ψ i z = lineDeriv ℝ ψ z direction := by
      change fderiv ℝ slice z.2.p e = lineDeriv ℝ ψ z direction
      rw [← hline.deriv]
      rfl
    _ = fderiv ℝ ψ z direction := by
      exact (hψ.differentiable (by norm_num) z).lineDeriv_eq_fderiv

private theorem gradP_continuous {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) : Continuous (fun z => gradP ψ z) := by
  have hcoord (i : Fin d) : Continuous (fun z => gradP ψ z i) := by
    let v : ℝ × Phase d := (0, Phase.mk 0 (EuclideanSpace.single i 1))
    have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
    have hv : Continuous (fun z : ℝ × Phase d => fderiv ℝ ψ z v) :=
      hfd.clm_apply (continuous_const : Continuous fun _ : ℝ × Phase d => v)
    exact hv.congr fun z =>
      (spacetimePartial_eq_fderiv ψ hψ i z).symm.trans
        (spacetimePartial_eq_gradP ψ i z)
  have hpi : Continuous (fun z : ℝ × Phase d =>
      fun i : Fin d => gradP ψ z i) := continuous_pi hcoord
  have hto : Continuous (fun z : ℝ × Phase d =>
      WithLp.toLp 2 (fun i : Fin d => gradP ψ z i)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi
  simpa only [WithLp.toLp_ofLp] using hto

private theorem dT_eq_fderiv {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × Phase d) :
    dT ψ z = fderiv ℝ ψ z (1, (0 : Phase d)) := by
  have hb1 : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  have hc1 : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  have hb2 : IsBoundedSMul ℝ (ℝ × Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  have hc2 : ContinuousSMul ℝ (ℝ × Phase d) := IsBoundedSMul.continuousSMul
  have hcurve : HasDerivAt (fun t : ℝ => (t, z.2)) ((1 : ℝ), (0 : Phase d)) z.1 :=
    TauCeti.hasDerivAt_prodMk_left z.1 z.2
  have hcomp := (hψ.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt
    z.1 hcurve
  have hslice : HasDerivAt (fun t : ℝ => ψ (t, z.2))
      (fderiv ℝ ψ z ((1 : ℝ), (0 : Phase d))) z.1 := hcomp
  exact hslice.deriv

private theorem timeSlicePhaseTest {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : IsSmoothCompactTimePhaseTest ψ) (t : ℝ) :
    IsPhaseTest (fun x => ψ (t, x)) := by
  refine ⟨hψ.1.comp (by fun_prop), ?_⟩
  let K : Set (Phase d) := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hψ.2.image continuous_snd
  have hsupport : tsupport (fun x : Phase d => ψ (t, x)) ⊆ K := by
    intro x hx
    have hpull : x ∈ (fun x : Phase d => (t, x)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hK.of_isClosed_subset
    (isClosed_tsupport (f := fun x : Phase d => ψ (t, x))) hsupport

private theorem continuousBoundOfSupportSubsetCompact {α : Type*}
    [TopologicalSpace α] [PseudoMetricSpace α] {f : α → ℝ}
    (hf : Continuous f) (K : Set α) (hK : IsCompact K)
    (hsupp : Function.support f ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · exact (hC x hx).trans (le_max_left _ _)
  · have hzero : f x = 0 := by
      by_contra hne
      exact hx (hsupp (by simpa [Function.mem_support] using hne))
    simp [hzero]

private theorem dT_tsupport_subset {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) :
    tsupport (dT ψ) ⊆ tsupport ψ := by
  have heq : dT ψ = fun z => fderiv ℝ ψ z (1, (0 : Phase d)) := by
    funext z
    exact dT_eq_fderiv ψ hψ z
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (1, (0 : Phase d))

private theorem stationaryAdjointFunctionSupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (χ : Phase d → ℝ)
    (hχ : ContDiff ℝ 2 χ) :
    Function.support (fun x : Phase d =>
      gibbsAdjointTestOperator .forward U γ ε (fun z => χ z.2) (0, x))
      ⊆ tsupport χ := by
  intro x hx
  by_contra hxK
  have hzero : χ =ᶠ[𝓝 x] (fun _ : Phase d => (0 : ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hxK
    exact hxK
  have hder := lionsStationaryDerivatives_congr χ (fun _ => (0 : ℝ)) x
    hχ.contDiffAt hzero
  have hOp : gibbsAdjointTestOperator .forward U γ ε
      (fun z => χ z.2) (0, x) = 0 := by
    unfold gibbsAdjointTestOperator adjOp
    rw [hder.1, hder.2.1, hder.2.2]
    simp [gradQ, gradP, lapP]
  exact hx (by simpa [Function.mem_support] using hOp)

set_option linter.style.haveILetI false in
private theorem unitWeakMomentumGradientSpacetime {d : ℕ} (T : ℝ) (_hT : 0 < T) :
    HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d)))
      (fun _ : ℝ × Phase d => (1 : ℝ)) (fun _ => (0 : Pos d)) := by
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))
  refine ⟨isOpen_Ioo.prod isOpen_univ, aestronglyMeasurable_zero, ?_, ?_, ?_⟩
  · intro K hK hKD
    letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const (1 : ℝ)
  · intro K hK hKD
    exact MemLp.zero
  · intro ψ hψ hψD i
    let f : ℝ × Phase d → ℝ := fun z => spacetimeMomentumPartial ψ i z
    have hfcont : Continuous f := by
      let v : ℝ × Phase d := (0, Phase.mk 0 (EuclideanSpace.single i 1))
      have hfd : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by norm_num)
      have hvcont : Continuous (fun z : ℝ × Phase d => fderiv ℝ ψ z v) :=
        hfd.clm_apply continuous_const
      convert hvcont using 1
      funext z
      simpa [v] using spacetimePartial_eq_fderiv ψ hψ.1 i z
    have hfsupport : Function.support f ⊆ tsupport ψ := by
      intro z hz
      by_contra hzK
      have hzgrad := gradP_eq_zero_of_notMem_tsupport ψ z hzK
      have hzero : f z = 0 := by
        dsimp [f]
        rw [spacetimePartial_eq_gradP]
        exact congrArg (fun v : Pos d => v i) hzgrad
      exact hz (by simp [hzero])
    have hfc : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact hψ.2 hfsupport
    have hfint : Integrable f volume := hfcont.integrable_of_hasCompactSupport hfc
    let v : ℝ × Phase d := (0, Phase.mk 0 (EuclideanSpace.single i 1))
    have hglobal : ∫ z, f z ∂volume = 0 := by
      dsimp [f]
      rw [show (fun z => spacetimeMomentumPartial ψ i z) =
        fun z => fderiv ℝ ψ z v by
          funext z
          simpa [v] using spacetimePartial_eq_fderiv ψ hψ.1 i z]
      simpa [v] using TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (hψ.1.of_le (by norm_num)) hψ.2
        (0, Phase.mk 0 (EuclideanSpace.single i 1))
    have hfout : ∀ z, z ∉ D → f z = 0 := by
      intro z hzD
      have hzK : z ∉ tsupport ψ := fun hzK => hzD (hψD hzK)
      have hzgrad := gradP_eq_zero_of_notMem_tsupport ψ z hzK
      dsimp [f]
      rw [spacetimePartial_eq_gradP]
      exact congrArg (fun v : Pos d => v i) hzgrad
    have hset : (∫ z in D, f z ∂volume) = ∫ z, f z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hfout
    change (∫ z in D, (1 : ℝ) * f z ∂volume) =
      -∫ z in D, (0 : Pos d) i * ψ z ∂volume
    simpa [hset, f] using hglobal

private theorem memLpOfBoundFinite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f 2 μ :=
  MemLp.of_bound hf C hC

private theorem locallyMemLpUncurryOfBounded {d : ℕ}
    (T : ℝ) (w : ℝ → Phase d → ℝ) (hmeas : Measurable (Function.uncurry w))
    (C : ℝ) (hC : ∀ t ≥ 0, ∀ x, |w t x| ≤ C) :
    LocallyMemLpOn volume (Ioo 0 T ×ˢ (univ : Set (Phase d)))
      (Function.uncurry w) := by
  intro K hK hKD
  have hfinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hmeasK : AEStronglyMeasurable (Function.uncurry w) (volume.restrict K) :=
    hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  apply @memLpOfBoundFinite (ℝ × Phase d) _ (volume.restrict K) hfinite
    (Function.uncurry w) hmeasK C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  change ‖w z.1 z.2‖ ≤ C
  rw [Real.norm_eq_abs]
  exact hC z.1 (le_of_lt (hKD hz).1.1) z.2

private theorem integrableOfMemLpFinite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    [IsFiniteMeasure μ] (f : α → E) (hf : MemLp f 2 μ) : Integrable f μ :=
  hf.integrable (by norm_num)

private theorem locallyIntegrableOfLocallyMemLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → E)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hfinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact @integrableOfMemLpFinite (ℝ × Phase d) E _ _ _
    (volume.restrict K) hfinite f (hf K hK hKD)

private theorem frozenWeakGradientOnFiniteStrip {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε T k : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (univ : Set (Phase d))) (Function.uncurry w)
      (Function.uncurry (Classical.choose hw.grad)) := by
  let D := Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))
  let G0 := Classical.choose hw.grad
  let G : ℝ × Phase d → Pos d := Function.uncurry G0
  rcases hw.bdd with ⟨C, hC⟩
  have hUlocal := locallyMemLpUncurryOfBounded T w hw.meas C hC
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hGspec := Classical.choose_spec hw.grad
  obtain ⟨_, hGweighted⟩ := boundedStripWeighted U qa qb hU γ ε T k hε B w hw hT
  have hGlocal : LocallyMemLpOn volume D G := by
    exact stripLocalLpOfWeighted U qa qb hU ε T hε G hGweighted
  have hUlI := locallyIntegrableOfLocallyMemLp D hD (Function.uncurry w) hUlocal
  have hGlI := locallyIntegrableOfLocallyMemLp D hD G hGlocal
  refine ⟨hD, hGspec.1.aestronglyMeasurable, hUlocal, hGlocal, ?_⟩
  intro ψ hψ hψD i
  let K := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hKD : K ⊆ D := hψD
  have hUonK := hUlI.integrableOn_compact_subset hKD hK
  have hGonK := hGlI.integrableOn_compact_subset hKD hK
  have hgradCont := gradP_continuous ψ hψ.1
  let fL : ℝ × Phase d → Pos d := fun z => (Function.uncurry w) z • gradP ψ z
  let fR : ℝ × Phase d → Pos d := fun z => ψ z • G z
  have hsL : Function.support fL ⊆ K := by
    intro z hz
    by_contra hnotK
    have hgrad0 := gradP_eq_zero_of_notMem_tsupport ψ z hnotK
    exact hz (by simp [fL, hgrad0])
  have hsR : Function.support fR ⊆ K := by
    intro z hz
    by_contra hnotK
    have hψ0 : ψ z = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnotK).self_of_nhds
    exact hz (by simp [fR, hψ0])
  have hLk : IntegrableOn fL K volume := by
    have hprod := hUonK.smul_continuousOn hgradCont.continuousOn hK
    simpa [fL, smul_eq_mul] using hprod
  have hRk : IntegrableOn fR K volume := by
    have hprod := hGonK.continuousOn_smul hψ.1.continuous.continuousOn hK
    simpa [fR] using hprod
  have hLint : Integrable fL volume :=
    (integrableOn_iff_integrable_of_support_subset hsL).mp hLk
  have hRint : Integrable fR volume :=
    (integrableOn_iff_integrable_of_support_subset hsR).mp hRk
  have hFrozen := hGspec.2.2 ψ hψ
    (hψD.trans (by
      intro z hz
      exact ⟨hz.1.1, Set.mem_univ _⟩))
  have hFrozenCoord := congrArg
    ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap) hFrozen
  have hGlobal : (∫ z, (Function.uncurry w) z * spacetimeMomentumPartial ψ i z ∂volume) =
      -∫ z, ψ z * G z i ∂volume := by
    have hprojL := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj i) hLint
    have hprojR := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj i) hRint
    have hcoord : (∫ z, (EuclideanSpace.proj i) (fL z) ∂volume) =
        -∫ z, (EuclideanSpace.proj i) (fR z) ∂volume := by
      calc
        _ = (EuclideanSpace.proj i) (∫ z, fL z ∂volume) := hprojL
        _ = -(EuclideanSpace.proj i) (∫ z, fR z ∂volume) := by
          simpa [fL, fR, G, G0, Function.uncurry] using hFrozenCoord
        _ = -∫ z, (EuclideanSpace.proj i) (fR z) ∂volume := by rw [← hprojR]
    simpa [fL, fR, spacetimePartial_eq_gradP, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul] using hcoord
  have hLout : ∀ z, z ∉ D →
      (Function.uncurry w) z * spacetimeMomentumPartial ψ i z = 0 := by
    intro z hzD
    have hnK : z ∉ K := fun hzK => hzD (hKD hzK)
    have hgrad0 := gradP_eq_zero_of_notMem_tsupport ψ z hnK
    simp [spacetimePartial_eq_gradP, hgrad0]
  have hRout : ∀ z, z ∉ D → ψ z * G z i = 0 := by
    intro z hzD
    have hnK : z ∉ K := fun hzK => hzD (hKD hzK)
    have hψ0 : ψ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnK).self_of_nhds
    simp [hψ0]
  have hLset : (∫ z in D, (Function.uncurry w) z * spacetimeMomentumPartial ψ i z
      ∂volume) = ∫ z, (Function.uncurry w) z * spacetimeMomentumPartial ψ i z ∂volume :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall hLout)
  have hRset : (∫ z in D, ψ z * G z i ∂volume) =
      ∫ z, ψ z * G z i ∂volume :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall hRout)
  have hcomm : (∫ z in D, G z i * ψ z ∂volume) =
      ∫ z in D, ψ z * G z i ∂volume := by
    apply setIntegral_congr_fun hD.measurableSet
    intro z hz
    ring
  calc
    (∫ z in D, (Function.uncurry w) z * spacetimeMomentumPartial ψ i z ∂volume) =
        ∫ z, (Function.uncurry w) z * spacetimeMomentumPartial ψ i z ∂volume := hLset
    _ = -∫ z, ψ z * G z i ∂volume := hGlobal
    _ = -∫ z in D, G z i * ψ z ∂volume := by rw [← hRset, ← hcomm]

private theorem frozenWeakRestrictsToFiniteStrip {d : ℕ} (U : Pos d → ℝ)
    (γ ε T k : ℝ) (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) (hT : 0 < T) :
    GKEK.KineticCauchyWeakForm .forward U γ ε T
      (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x)
      (fun _ => 0) (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) w := by
  change ∀ ψ, IsFiniteStripCauchyTest T ψ → _
  intro ψ hψ
  let ψT := cutoffBefore T ψ
  have hψT : IsTest ψT := cutoffBefore_isTest T ψ hψ.1 hψ.2
  have hweak := hw.weak ψT hψT
  let Lcut : ℝ → ℝ := fun t => ∫ x,
    w t x * (-dT ψT (t, x) - adjOp U γ ε ψT (t, x) +
      k * B.indicator (fun _ => (1 : ℝ)) x * ψT (t, x)) ∂gibbs U ε
  let Lψ : ℝ → ℝ := fun t => ∫ x,
    w t x * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) +
      k * B.indicator (fun _ => (1 : ℝ)) x * ψ (t, x)) ∂gibbs U ε
  have htime : (∫ t in Ioi (0 : ℝ), Lcut t ∂volume) =
      ∫ t in Ioo (0 : ℝ) T, Lψ t ∂volume := by
    calc
      (∫ t in Ioi (0 : ℝ), Lcut t ∂volume) =
          ∫ t in Ioo (0 : ℝ) T, Lcut t ∂volume := by
        apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          measurableSet_Ioi.nullMeasurableSet Ioo_subset_Ioi_self
        filter_upwards with t ht
        rcases ht with ⟨htpos, htnot⟩
        have htge : T ≤ t := le_of_not_gt (fun hlt => htnot ⟨htpos, hlt⟩)
        have hzero : ∀ x, -dT ψT (t, x) - adjOp U γ ε ψT (t, x) +
            k * B.indicator (fun _ => (1 : ℝ)) x * ψT (t, x) = 0 := by
          intro x
          have h := cutoffBefore_forwardTestTerm U γ ε T
            (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) ψ hψ.2 (t, x)
          simpa [ψT, not_lt_of_ge htge, gibbsAdjointTestOperator] using h
        have hfun : (fun x => w t x * (-dT ψT (t, x) - adjOp U γ ε ψT (t, x) +
            k * B.indicator (fun _ => (1 : ℝ)) x * ψT (t, x))) = fun _ => 0 := by
          funext x
          simp [hzero x]
        simp [Lcut, hfun]
      _ = ∫ t in Ioo (0 : ℝ) T, Lψ t ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply integral_congr_ae
        filter_upwards with x
        have h := cutoffBefore_forwardTestTerm U γ ε T
          (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) ψ hψ.2 (t, x)
        simpa [Lcut, Lψ, ψT, ht.2, gibbsAdjointTestOperator] using
          congrArg (fun y => w t x * y) h
  have hweak' : (∫ t in Ioi (0 : ℝ), Lcut t ∂volume) =
      ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψT (0, x) ∂gibbs U ε := by
    dsimp [Lcut, ψT]
    exact hweak
  have hinitial : (∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψT (0, x)
      ∂gibbs U ε) = ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψ (0, x)
      ∂gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    simp [ψT, cutoffBefore, hT]
  rw [htime, hinitial] at hweak'
  simpa [Lψ, gibbsAdjointTestOperator] using hweak'

private theorem memLpTopOfMeasurableBound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (D : Set α) (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f ⊤ (μ.restrict D) := by
  apply memLp_top_of_bound (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
  filter_upwards with x
  exact hC x

private theorem measurableOnDomain_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (D : Set α) (f : α → β)
    (hf : Measurable f) : GKEK.MeasurableOnDomain D f := by
  change Measurable (fun x : {x // x ∈ D} => f x.1)
  exact hf.comp measurable_subtype_coe

private theorem terminalMeasurableSet {d : ℕ} (U : Pos d → ℝ) (lam : ℝ)
    (q : Pos d) (B : Set (Phase d))
    (hB : GKEK.IsTerminal U lam q B) : MeasurableSet B := by
  obtain ⟨θ, r, hθ, hr, rfl⟩ := hB.1
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hq' : Continuous (fun x : Phase d => x.q - q) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : Phase d => x.p + θ • (x.q - q)) :=
    hp.add ((continuous_const : Continuous fun _ : Phase d => θ).smul hq')
  have henergy : Continuous (fun x : Phase d =>
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2) := by
    exact (continuous_norm.comp hq').pow 2 |>.add
      ((continuous_norm.comp hp').pow 2)
  have hclosed : IsClosed {x : Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2} :=
    isClosed_le henergy continuous_const
  exact hclosed.measurableSet

private theorem standingConfined {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
  obtain ⟨c, hc, C, hC⟩ := hU.coercive
  exact ⟨c, max C 0, hc, le_max_right _ 0,
    fun q => (sub_le_sub_left (le_max_left C 0) _).trans (hC q)⟩

private theorem frozenKineticCauchySolution {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    [IsFiniteMeasure (gibbs U ε)] (k : ℝ) (hk : 0 < k)
    (B : Set (Phase d)) (hBmeas : MeasurableSet B)
    (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg
      hConf γ hγ ε hε (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x)
      (fun _ => 0) (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) w := by
  let f : Phase d → ℝ := (Bᶜ).indicator (fun _ => (1 : ℝ))
  let g : ℝ × Phase d → ℝ := fun _ => 0
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  have hfmeas : Measurable f := by
    exact measurable_const.indicator (MeasurableSet.compl hBmeas)
  have hκmeas : Measurable κ := by
    exact measurable_const.mul (measurable_const.indicator hBmeas)
  have hgmeas : Measurable g := measurable_const
  have hfbound : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hκbound : ∀ x, ‖κ x‖ ≤ |k| := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx]
    · simp [κ, hx]
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, le_of_lt hk]
    · simp [κ, hx]
  have hdata (T : ℝ) : GKEK.IsBoundedKineticCauchyData T f g κ := by
    refine ⟨memLpTopOfMeasurableBound volume univ f hfmeas 1 hfbound,
      ?_, memLpTopOfMeasurableBound volume univ κ hκmeas |k| hκbound, ?_⟩
    · exact memLpTopOfMeasurableBound volume (Ioo (0 : ℝ) T ×ˢ univ)
        g hgmeas 0 (by intro z; simp [g])
    · filter_upwards with x
      exact hκnonneg x
  change GKEK.MeasurableOnDomain univ f ∧
      GKEK.MeasurableOnDomain univ κ ∧
      GKEK.MeasurableOnDomain (Ioi (0 : ℝ) ×ˢ (univ : Set (Phase d))) g ∧
      GKEK.EssentiallyBoundedOn volume univ f ∧
      GKEK.EssentiallyBoundedOn volume univ κ ∧
      GKEK.EssentiallyBoundedOn volume
        (Ioi (0 : ℝ) ×ˢ (univ : Set (Phase d))) g ∧
      (∀ᵐ x ∂volume, 0 ≤ κ x) ∧
      ∀ T : ℝ, 0 < T →
        GKEK.IsKineticCauchySolution .forward U γ ε T f g κ w
  refine ⟨measurableOnDomain_of_measurable univ f hfmeas,
    measurableOnDomain_of_measurable univ κ hκmeas,
    measurableOnDomain_of_measurable (Ioi (0 : ℝ) ×ˢ univ) g hgmeas,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact memLpTopOfMeasurableBound volume univ f hfmeas 1 hfbound
  · exact memLpTopOfMeasurableBound volume univ κ hκmeas |k| hκbound
  · exact memLpTopOfMeasurableBound volume (Ioi (0 : ℝ) ×ˢ univ) g hgmeas 0
      (by intro z; simp [g])
  · filter_upwards with x
    exact hκnonneg x
  · intro T hT
    rcases hw.bdd with ⟨M, hM⟩
    have hstripBound : GKEK.EssentiallyBoundedOn volume
        (Icc 0 T ×ˢ (univ : Set (Phase d))) (Function.uncurry w) := by
      apply memLp_top_of_bound
        (hw.meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
        with z hz
      change ‖w z.1 z.2‖ ≤ M
      rw [Real.norm_eq_abs]
      exact hM z.1 hz.1.1 z.2
    have hgraphWeighted := boundedStripWeighted U qa qb hU γ ε T k hε B w hw hT
    have hweakGrad := frozenWeakGradientOnFiniteStrip U qa qb hU γ ε T k hε hT B w hw
    have hgraph : GKEK.KineticCauchyGraphSpace U ε T w := by
      refine ⟨Function.uncurry (Classical.choose hw.grad), hgraphWeighted.1,
        hgraphWeighted.2, hweakGrad⟩
    have hslice : ∀ t ∈ Icc 0 T, MemLp (w t) 2 (gibbs U ε) := by
      intro t ht
      have hwt : Measurable (w t) := by
        simpa [Function.uncurry, Function.comp_def] using
          hw.meas.comp (measurable_const.prodMk measurable_id)
      apply MemLp.of_bound hwt.aestronglyMeasurable M
      filter_upwards with x
      change ‖w t x‖ ≤ M
      rw [Real.norm_eq_abs]
      exact hM t ht.1 x
    have hcont : ∀ t₀ ∈ Icc 0 T,
        Tendsto (fun t => ∫ x, (w t x - w t₀ x) ^ 2 ∂gibbs U ε)
          (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      intro t₀ ht₀
      exact (hw.cont_L2 t₀ ht₀.1).mono_left
        (nhdsWithin_mono t₀ (show Icc (0 : ℝ) T ⊆ Ici 0 by
          intro t ht
          exact ht.1))
    have hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ w := by
      exact frozenWeakRestrictsToFiniteStrip U γ ε T k B w hw hT
    refine ⟨⟨hT, hdata T⟩, hstripBound, hw.init, hgraph, hslice, hcont, hweak⟩

private theorem terminalFrozenKineticCauchySolution {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k lam : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (B : Set (Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg
      (standingConfined U qa qb hU) γ hγ ε hε
      (fun x => Bᶜ.indicator (fun _ => (1 : ℝ)) x)
      (fun _ => 0) (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) w := by
  exact @frozenKineticCauchySolution d U qa qb hU
    (standingConfined U qa qb hU) γ ε hγ hε
    (finiteMassAndBounds U qa qb hU ε hε).1 k hk B
    (terminalMeasurableSet U lam qb B hB) w hw

private theorem constantUnitCauchyAdmissible {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε T k lam : ℝ) (_hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (B : Set (Phase d)) (hB : IsTerminal U lam qb B) (hk : 0 < k) :
    KineticCauchyComparisonAdmissible U ε T
      (fun _ => (1 : ℝ)) (fun _ : ℝ × Phase d => (0 : ℝ))
      (fun x => k * B.indicator (fun _ => (1 : ℝ)) x)
      (fun _ _ => (1 : ℝ)) := by
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let u : ℝ → Phase d → ℝ := fun _ _ => 1
  let : IsFiniteMeasure (gibbs U ε) := (finiteMassAndBounds U qa qb hU ε hε).1
  have hBm : MeasurableSet B := terminalMeasurableSet U lam qb B hB
  have hκm : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hBm)
  have hκb : ∀ x, ‖κ x‖ ≤ |k| := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx]
    · simp [κ, hx]
  have hκ0 : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, le_of_lt hk]
    · simp [κ, hx]
  have hData : IsBoundedKineticCauchyData T (fun _ => (1 : ℝ))
      (fun _ : ℝ × Phase d => (0 : ℝ)) κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change MemLp (fun _ : Phase d => (1 : ℝ)) ⊤ (volume.restrict univ)
      exact memLpTopOfMeasurableBound volume univ (fun _ : Phase d => (1 : ℝ))
        measurable_const 1 (fun _ => by simp)
    · change MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) ⊤
        (volume.restrict (Ioo 0 T ×ˢ (univ : Set (Phase d))))
      exact memLpTopOfMeasurableBound volume (Ioo 0 T ×ˢ univ)
        (fun _ : ℝ × Phase d => 0) measurable_const 0 (fun _ => by simp)
    · change MemLp κ ⊤ (volume.restrict univ)
      exact memLpTopOfMeasurableBound volume univ κ hκm |k| hκb
    · filter_upwards with x
      exact hκ0 x
  have hBound : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (univ : Set (Phase d))) (Function.uncurry u) := by
    change MemLp (Function.uncurry u) ⊤
      (volume.restrict (Icc 0 T ×ˢ (univ : Set (Phase d))))
    exact memLpTopOfMeasurableBound volume (Icc 0 T ×ˢ univ)
      (Function.uncurry u) (by fun_prop) 1 (by
        intro z
        simp [u, Function.uncurry])
  let : IsFiniteMeasure
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) :=
    pdeKineticEvolutionComparisonStripFinite U ε T hε hU.lip
      (standingConfined U qa qb hU)
  have hGraph : KineticCauchyGraphSpace U ε T u := by
    refine ⟨fun _ => (0 : Pos d), ?_, ?_, ?_⟩
    · change MemLp (Function.uncurry u) 2
        ((volume.restrict (Ioo 0 T)).prod (gibbs U ε))
      exact memLp_const (1 : ℝ)
    · exact MemLp.zero
    · convert unitWeakMomentumGradientSpacetime T hT using 1
      rfl
  have hCont : KineticL2ContinuousOnStrip U ε T u := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact memLp_const (1 : ℝ)
    · intro t ht
      have heq : (fun s => ∫ x, (u s x - u t x) ^ 2 ∂gibbs U ε) = fun _ => 0 := by
        funext s
        simp [u]
      rw [heq]
      exact tendsto_const_nhds
  refine ⟨hT, hData, hBound, hGraph, hCont, ?_⟩
  filter_upwards with x
  rfl

private theorem constantUnitCauchySupersolution {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε T k lam : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (B : Set (Phase d)) (hB : IsTerminal U lam qb B) (hk : 0 < k) :
    IsKineticCauchySupersolution .forward U γ ε T
      (fun _ => (1 : ℝ)) (fun _ : ℝ × Phase d => (0 : ℝ))
      (fun x => k * B.indicator (fun _ => (1 : ℝ)) x)
      (fun _ _ => (1 : ℝ)) := by
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let u : ℝ → Phase d → ℝ := fun _ _ => 1
  have hFinite : IsFiniteMeasure (gibbs U ε) :=
    (finiteMassAndBounds U qa qb hU ε hε).1
  let : IsFiniteMeasure (gibbs U ε) := hFinite
  have hκm : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul
      (measurable_const.indicator (terminalMeasurableSet U lam qb B hB))
  have hκb : ∀ x, ‖κ x‖ ≤ |k| := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx]
  have hκ0 : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, le_of_lt hk]
    · simp [κ, hx]
  have hAdm := constantUnitCauchyAdmissible U qa qb hU γ ε T k lam
    hγ hε hT B hB hk
  refine ⟨hAdm, ?_⟩
  intro ψ hψ hψD hψnonneg
  let K : Set (ℝ × Phase d) := tsupport ψ
  let Kx : Set (Phase d) := Prod.snd '' K
  let μstrip : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) T)).prod (gibbs U ε)
  have hK : IsCompact K := hψ.2
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hψbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖ψ z‖ ≤ C :=
    continuousBoundOfSupportSubsetCompact hψ.1.continuous K hK (subset_tsupport ψ)
  rcases hψbound with ⟨Cψ, hCψ, hψbound⟩
  have hdTcont : Continuous (dT ψ) := by
    have hfd : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by norm_num)
    have hdt' : Continuous (fun z : ℝ × Phase d =>
        fderiv ℝ ψ z (1, (0 : Phase d))) := hfd.clm_apply continuous_const
    exact hdt'.congr (fun z => (dT_eq_fderiv ψ hψ.1 z).symm)
  have hdTsupp : Function.support (dT ψ) ⊆ K :=
    (subset_tsupport (dT ψ)).trans (dT_tsupport_subset ψ hψ.1)
  obtain ⟨Cdt, hCdt, hdtbound⟩ :=
    continuousBoundOfSupportSubsetCompact hdTcont K hK hdTsupp
  have hStripFinite : IsFiniteMeasure μstrip := by
    exact pdeKineticEvolutionComparisonStripFinite U ε T hε hU.lip
      (standingConfined U qa qb hU)
  let : IsFiniteMeasure μstrip := hStripFinite
  have hdtProd : Integrable (dT ψ) μstrip := by
    have hmeas : AEStronglyMeasurable (dT ψ) μstrip :=
      hdTcont.measurable.aestronglyMeasurable
    exact Integrable.of_bound hmeas Cdt (ae_of_all _ hdtbound)
  have hκψmeas : Measurable (fun z : ℝ × Phase d => κ z.2 * ψ z) := by
    exact (hκm.comp measurable_snd).mul hψ.1.continuous.measurable
  have hκψbound : ∀ z : ℝ × Phase d, ‖κ z.2 * ψ z‖ ≤ |k| * Cψ := by
    intro z
    calc
      ‖κ z.2 * ψ z‖ = ‖κ z.2‖ * ‖ψ z‖ := norm_mul _ _
      _ ≤ |k| * Cψ := mul_le_mul (hκb z.2) (hψbound z)
        (norm_nonneg _) (abs_nonneg _)
  have hκψProd : Integrable (fun z : ℝ × Phase d => κ z.2 * ψ z) μstrip := by
    exact Integrable.of_bound hκψmeas.aestronglyMeasurable (|k| * Cψ)
      (ae_of_all _ hκψbound)
  have hdtNest :
      (∫ t in Ioo (0 : ℝ) T, ∫ x, dT ψ (t, x) ∂gibbs U ε ∂volume) =
        ∫ z, dT ψ z ∂μstrip := by
    simpa [μstrip] using (integral_prod (dT ψ) hdtProd).symm
  have hdtZero :
      (∫ t in Ioo (0 : ℝ) T, ∫ x, dT ψ (t, x) ∂gibbs U ε ∂volume) = 0 := by
    rw [hdtNest, integral_prod_symm (dT ψ) hdtProd]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    let φx : ℝ → ℝ := fun t => ψ (t, x)
    have hφx : ContDiff ℝ ∞ φx := by
      dsimp [φx]
      exact hψ.1.comp (by fun_prop)
    have hzero (t : ℝ) (ht : t = 0 ∨ t = T) : φx t = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hz' : (t, x) ∈ tsupport ψ := by
        have hcomp := tsupport_comp_subset_preimage
          (fun z : ℝ × Phase d => ψ z)
          (show Continuous (fun s : ℝ => (s, x)) by fun_prop) hz
        simpa [φx, Function.comp_def] using hcomp
      have ht' : t ∈ Ioo (0 : ℝ) T := (hψD hz').1
      rcases ht with ht0 | htT
      · rw [ht0] at ht'
        exact (lt_irrefl 0) ht'.1
      · rw [htT] at ht'
        exact (lt_irrefl T) ht'.2
    have hfund :
        (∫ t in (0 : ℝ)..T, deriv φx t ∂volume) = φx T - φx 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => (hφx.differentiable (by norm_num)).differentiableAt)
        ((hφx.continuous_deriv (by norm_num)).intervalIntegrable 0 T)
    have hfund' : (∫ t in Ioo (0 : ℝ) T, deriv φx t ∂volume) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT.le]
      rw [hfund]
      simp [hzero]
    simpa [φx, dT] using hfund'
  have hκNest :
      (∫ t in Ioo (0 : ℝ) T, ∫ x, κ x * ψ (t, x) ∂gibbs U ε ∂volume) =
        ∫ z, κ z.2 * ψ z ∂μstrip := by
    simpa [μstrip] using (integral_prod (fun z : ℝ × Phase d => κ z.2 * ψ z)
      hκψProd).symm
  have hκNestNonneg : 0 ≤
      (∫ t in Ioo (0 : ℝ) T, ∫ x, κ x * ψ (t, x) ∂gibbs U ε ∂volume) := by
    rw [hκNest]
    apply integral_nonneg
    intro z
    exact mul_nonneg (hκ0 z.2) (hψnonneg z)
  have hInner (t : ℝ) :
      (∫ x, (1 : ℝ) *
        (-dT ψ (t, x) - gibbsAdjointTestOperator .forward U γ ε ψ (t, x) +
          κ x * ψ (t, x)) ∂gibbs U ε) =
      -(∫ x, dT ψ (t, x) ∂gibbs U ε) +
        ∫ x, κ x * ψ (t, x) ∂gibbs U ε := by
    let χ : Phase d → ℝ := fun x => ψ (t, x)
    have hχ : IsPhaseTest χ := timeSlicePhaseTest ψ hψ t
    have hIBP := lionsWeightedIntegrationByParts U γ ε hγ hε hU.lip
      (fun _ => (0 : ℝ)) χ contDiff_const hχ
    have hAdjZero :
        (∫ x, gibbsAdjointTestOperator .forward U γ ε
          (fun z => χ z.2) (0, x) ∂gibbs U ε) = 0 := by
      simpa [gibbsAdjointTestOperator] using hIBP.2
    have hOpSupport := stationaryAdjointFunctionSupport U γ ε χ
      (hχ.1.of_le (by norm_num))
    obtain ⟨_, ⟨_, _, hBounds⟩⟩ :=
      lionsStationaryGibbsOperator_compactBounds U γ ε hγ hε hU.lip
        (tsupport χ) hχ.2
    have hOpInt : Integrable
        (fun x => gibbsAdjointTestOperator .forward U γ ε
          (fun z => χ z.2) (0, x)) (gibbs U ε) := by
      simpa [gibbsAdjointTestOperator] using
        (hBounds .forward χ (hχ.1.of_le (by norm_num))).2.2
          (fun _ => (1 : ℝ)) continuous_const (Or.inr hOpSupport)
    have hdtInt : Integrable (fun x : Phase d => dT ψ (t, x)) (gibbs U ε) :=
      Integrable.of_bound
        (hdTcont.measurable.comp (continuous_const.prodMk continuous_id).measurable
          |>.aestronglyMeasurable)
        Cdt (ae_of_all _ (fun x => hdtbound (t, x)))
    have hκχInt : Integrable (fun x : Phase d => κ x * χ x) (gibbs U ε) := by
      have hmeas : Measurable (fun x : Phase d => κ x * χ x) :=
        hκm.mul hχ.1.continuous.measurable
      have hbound : ∀ x, ‖κ x * χ x‖ ≤ |k| * Cψ := by
        intro x
        calc
          ‖κ x * χ x‖ = ‖κ x‖ * ‖χ x‖ := norm_mul _ _
          _ ≤ |k| * Cψ := mul_le_mul (hκb x) (by simpa [χ] using hψbound (t, x))
            (norm_nonneg _) (abs_nonneg _)
      exact Integrable.of_bound hmeas.aestronglyMeasurable (|k| * Cψ)
        (ae_of_all _ hbound)
    have hOpMatch (x : Phase d) :
        gibbsAdjointTestOperator .forward U γ ε ψ (t, x) =
          gibbsAdjointTestOperator .forward U γ ε
            (fun z => χ z.2) (0, x) := by
      rfl
    have hOpInt' : Integrable (fun x => gibbsAdjointTestOperator .forward
        U γ ε ψ (t, x)) (gibbs U ε) :=
      hOpInt.congr (Filter.Eventually.of_forall fun x => (hOpMatch x).symm)
    have hOpIntEq : (∫ x, gibbsAdjointTestOperator .forward U γ ε
        ψ (t, x) ∂gibbs U ε) = 0 := by
      calc
        _ = ∫ x, gibbsAdjointTestOperator .forward U γ ε
            (fun z => χ z.2) (0, x) ∂gibbs U ε :=
          integral_congr_ae (Filter.Eventually.of_forall hOpMatch)
        _ = 0 := hAdjZero
    have hdtOpIntegral :
        (∫ x, -dT ψ (t, x) - gibbsAdjointTestOperator .forward
          U γ ε ψ (t, x) ∂gibbs U ε) =
        (∫ x, -dT ψ (t, x) ∂gibbs U ε) -
          (∫ x, gibbsAdjointTestOperator .forward U γ ε
            ψ (t, x) ∂gibbs U ε) :=
      integral_sub hdtInt.neg hOpInt'
    calc
      _ = ∫ x, ((-dT ψ (t, x) - gibbsAdjointTestOperator .forward
          U γ ε ψ (t, x)) + κ x * ψ (t, x)) ∂gibbs U ε := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = (∫ x, -dT ψ (t, x) - gibbsAdjointTestOperator .forward
          U γ ε ψ (t, x) ∂gibbs U ε) +
            ∫ x, κ x * ψ (t, x) ∂gibbs U ε :=
          integral_add (hdtInt.neg.sub hOpInt') hκχInt
      _ = -(∫ x, dT ψ (t, x) ∂gibbs U ε) +
          ∫ x, κ x * ψ (t, x) ∂gibbs U ε := by
        rw [hdtOpIntegral, integral_neg, hOpIntEq]
        ring
  have hOuter :
      (∫ t in Ioo (0 : ℝ) T, ∫ x, (1 : ℝ) *
        (-dT ψ (t, x) - gibbsAdjointTestOperator .forward U γ ε ψ (t, x) +
          κ x * ψ (t, x)) ∂gibbs U ε ∂volume) =
      -(∫ t in Ioo (0 : ℝ) T, ∫ x, dT ψ (t, x) ∂gibbs U ε ∂volume) +
        (∫ t in Ioo (0 : ℝ) T, ∫ x, κ x * ψ (t, x) ∂gibbs U ε ∂volume) := by
    calc
      _ = ∫ t in Ioo (0 : ℝ) T,
          (-(∫ x, dT ψ (t, x) ∂gibbs U ε) +
            ∫ x, κ x * ψ (t, x) ∂gibbs U ε) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hInner
      _ = (∫ t in Ioo (0 : ℝ) T,
          -(∫ x, dT ψ (t, x) ∂gibbs U ε) ∂volume) +
          ∫ t in Ioo (0 : ℝ) T,
            (∫ x, κ x * ψ (t, x) ∂gibbs U ε) ∂volume :=
        integral_add (hdtProd.integral_prod_left.neg)
          hκψProd.integral_prod_left
      _ = _ := by rw [integral_neg]
  rw [hOuter, hdtZero]
  simpa [κ] using hκNestNonneg


private theorem frozenUnitUpperSlices {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k lam T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hk : 0 < k) (hT : 0 < T) (B : Set (Phase d))
    (hB : IsTerminal U lam qb B) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    ∀ t ∈ Icc (0 : ℝ) T, w t ≤ᵐ[gibbs U ε] fun _ => 1 := by
  let f : Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let g : ℝ × Phase d → ℝ := fun _ => 0
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let hConf := standingConfined U qa qb hU
  have hCauchy := terminalFrozenKineticCauchySolution U qa qb hU
    γ ε k lam hγ hε hk B hB w hw
  have hSol : IsKineticCauchySolution .forward U γ ε T f g κ w :=
    hCauchy.2.2.2.2.2.2.2 T hT
  have hWSub : IsKineticCauchySubsolution .forward U γ ε T f g κ w := by
    refine ⟨⟨hSol.data.1, hSol.data.2, hSol.bounded, hSol.graph,
      ⟨hSol.slice_L2, hSol.cont_L2⟩, hSol.initial⟩, ?_⟩
    intro ψ hψ hψD hψnonneg
    have hTerminalAvoid : Disjoint (tsupport ψ)
        ({T} ×ˢ (univ : Set (Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hSol.weak ψ ⟨hψ, hTerminalAvoid⟩
    have hψ0 (x : Phase d) : ψ (0, x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact (lt_irrefl (0 : ℝ)) (Set.mem_Ioo.mp (hψD hz).1).1
    have hInitial : (∫ x, f x * ψ (0, x) ∂gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      simp [hψ0 x]
    rw [hInitial, add_zero] at hweak
    exact le_of_eq hweak
  have hWSuper := constantUnitCauchySupersolution U qa qb hU γ ε T k lam
    hγ hε hT B hB hk
  have hfOrder : ∀ᵐ x ∂gibbs U ε, f x ≤ (fun _ : Phase d => (1 : ℝ)) x := by
    filter_upwards with x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hgOrder : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (gibbs U ε)),
      g z ≤ (fun _ : ℝ × Phase d => (0 : ℝ)) z :=
    Filter.Eventually.of_forall fun _ => le_rfl
  have hCompare := pdeKineticEvolutionComparison
    (Nat.pos_of_ne_zero (by
      intro hd0
      subst d
      exact hU.ne (Subsingleton.elim qa qb)))
    U γ ε T hγ hε hT hU.lip hU.nonneg hConf f
    (fun _ : Phase d => (1 : ℝ)) g
    (fun _ : ℝ × Phase d => (0 : ℝ)) κ w
    (fun _ _ => (1 : ℝ)) hWSub hWSuper hfOrder hgOrder
  intro t ht
  have h := hCompare t ht
  filter_upwards [h] with x hx
  simpa using hx

private theorem frozenNonnegativeSlices {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k lam T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hk : 0 < k) (hT : 0 < T) (B : Set (Phase d))
    (hB : IsTerminal U lam qb B) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ᵐ[gibbs U ε] w t := by
  let f : Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let g : ℝ × Phase d → ℝ := fun _ => 0
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let u0 : ℝ → Phase d → ℝ := fun _ _ => 0
  let hConf := standingConfined U qa qb hU
  let hFinite : IsFiniteMeasure (gibbs U ε) :=
    (finiteMassAndBounds U qa qb hU ε hε).1
  have hBmeas : MeasurableSet B := terminalMeasurableSet U lam qb B hB
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hBmeas)
  have hκbound : ∀ x, ‖κ x‖ ≤ |k| := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx]
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, le_of_lt hk]
    · simp [κ, hx]
  have hData0 : IsBoundedKineticCauchyData T (fun _ => 0) g κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change MemLp (fun _ : Phase d => (0 : ℝ)) ⊤ (volume.restrict univ)
      exact memLpTopOfMeasurableBound volume univ (fun _ : Phase d => 0)
        measurable_const 0 (fun _ => by simp)
    · change MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) ⊤
        (volume.restrict (Ioo 0 T ×ˢ (univ : Set (Phase d))))
      exact memLpTopOfMeasurableBound volume (Ioo 0 T ×ˢ univ)
        (fun _ : ℝ × Phase d => 0) measurable_const 0 (fun _ => by simp)
    · change MemLp κ ⊤ (volume.restrict univ)
      exact memLpTopOfMeasurableBound volume univ κ hκmeas |k| hκbound
    · filter_upwards with x
      exact hκnonneg x
  have hBound0 : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (univ : Set (Phase d))) (Function.uncurry u0) := by
    change MemLp (Function.uncurry u0) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))
    exact memLpTopOfMeasurableBound volume (Icc 0 T ×ˢ univ)
      (Function.uncurry u0) (by fun_prop) 0
      (by intro z; simp [Function.uncurry, u0])
  have hGrad0 : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (univ : Set (Phase d))) (Function.uncurry u0) (fun _ => 0) := by
    refine ⟨isOpen_Ioo.prod isOpen_univ, aestronglyMeasurable_zero, ?_, ?_, ?_⟩
    · intro K hK hKD
      change MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) 2
        (volume.restrict K)
      exact MemLp.zero
    · intro K hK hKD
      change MemLp (fun _ : ℝ × Phase d => (0 : Pos d)) 2
        (volume.restrict K)
      exact MemLp.zero
    · intro φ hφ hφD i
      simp [Function.uncurry, u0]
  have hGraph0 : KineticCauchyGraphSpace U ε T u0 := by
    refine ⟨fun _ => 0, ?_, ?_, hGrad0⟩
    · change MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) 2
        ((volume.restrict (Ioo 0 T)).prod (gibbs U ε))
      exact MemLp.zero
    · change MemLp (fun _ : ℝ × Phase d => (0 : Pos d)) 2
        ((volume.restrict (Ioo 0 T)).prod (gibbs U ε))
      exact MemLp.zero
  have hCont0 : KineticL2ContinuousOnStrip U ε T u0 := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact memLp_const 0
    · intro t ht
      have heq : (fun s => ∫ x,
          (u0 s x - u0 t x) ^ 2 ∂gibbs U ε) = fun _ => 0 := by
        funext s
        simp [u0]
      rw [heq]
      exact tendsto_const_nhds
  have hZeroSub : IsKineticCauchySubsolution .forward U γ ε T
      (fun _ => 0) g κ u0 := by
    refine ⟨⟨hT, hData0, hBound0, hGraph0, hCont0, ?_⟩, ?_⟩
    · exact Filter.Eventually.of_forall (fun _ => rfl)
    · intro ψ hψ hψD hψnonneg
      simp [u0, g]
  have hCauchy := terminalFrozenKineticCauchySolution U qa qb hU
    γ ε k lam hγ hε hk B hB w hw
  have hSol : IsKineticCauchySolution .forward U γ ε T f g κ w :=
    hCauchy.2.2.2.2.2.2.2 T hT
  have hWSuper : IsKineticCauchySupersolution .forward U γ ε T f g κ w := by
    refine ⟨⟨hSol.data.1, hSol.data.2, hSol.bounded, hSol.graph,
      ⟨hSol.slice_L2, hSol.cont_L2⟩, hSol.initial⟩, ?_⟩
    intro ψ hψ hψD hψnonneg
    have hTerminalAvoid : Disjoint (tsupport ψ)
        ({T} ×ˢ (univ : Set (Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hSol.weak ψ ⟨hψ, hTerminalAvoid⟩
    have hψ0 (x : Phase d) : ψ (0, x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact (lt_irrefl (0 : ℝ)) (Set.mem_Ioo.mp (hψD hz).1).1
    have hInitial : (∫ x, f x * ψ (0, x) ∂gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      simp [hψ0 x]
    rw [hInitial, add_zero] at hweak
    exact ge_of_eq hweak
  have hfOrder : ∀ᵐ x ∂gibbs U ε, (fun _ : Phase d => (0 : ℝ)) x ≤ f x := by
    filter_upwards with x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hgOrder : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (gibbs U ε)),
      g z ≤ g z := Filter.Eventually.of_forall (fun _ => by simp)
  have hCompare := pdeKineticEvolutionComparison
    (Nat.pos_of_ne_zero (by
      intro hd0
      subst d
      exact hU.ne (Subsingleton.elim qa qb)))
    U γ ε T hγ hε hT hU.lip hU.nonneg hConf
    (fun _ => 0) f g g κ u0 w hZeroSub hWSuper hfOrder hgOrder
  intro t ht
  have h := hCompare t ht
  filter_upwards [h] with x hx
  simpa using hx

private theorem locallyMemLpCoordinate {d : ℕ} (D : Set (ℝ × Phase d))
    {G : ℝ × Phase d → Pos d}
    (hG : LocallyMemLpOn volume D G)
    (i : Fin d) :
    LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem weakSpacetimeGradientUnique {d : ℕ} (D : Set (ℝ × Phase d))
    (hD : IsOpen D) (u : ℝ × Phase d → ℝ)
    (G H : ℝ × Phase d → Pos d)
    (hG : HasWeakMomentumGradientSpacetimeOn D u G)
    (hH : HasWeakMomentumGradientSpacetimeOn D u H) :
    G =ᵐ[volume.restrict D] H := by
  have hcoord (i : Fin d) :
      ∀ᵐ z ∂volume.restrict D, G z i = H z i := by
    have hGI := locallyIntegrableOfLocallyMemLp D hD (fun z => G z i)
      (locallyMemLpCoordinate D hG.2.2.2.1 i)
    have hHI := locallyIntegrableOfLocallyMemLp D hD (fun z => H z i)
      (locallyMemLpCoordinate D hH.2.2.2.1 i)
    have hDiffLoc := hGI.sub hHI
    have hzero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hD hDiffLoc
    have hzeroTests : ∀ φ : ℝ × Phase d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        ∫ z, φ z * (G z i - H z i) ∂volume = (0 : ℝ) := by
      intro φ hφ hφc hφD
      let K := tsupport φ
      have hK : IsCompact K := hφc
      have hKD : K ⊆ D := hφD
      have hGonK := hGI.integrableOn_compact_subset hKD hK
      have hHonK := hHI.integrableOn_compact_subset hKD hK
      have hsG : Function.support (fun z => φ z * G z i) ⊆ K := by
        intro z hz
        by_contra hnotK
        have hφzero : φ z = 0 := by
          by_contra hφnz
          have hsub : Function.support φ ⊆ tsupport φ := subset_tsupport φ
          exact hnotK (hsub (show z ∈ Function.support φ from hφnz))
        exact hz (by simp [hφzero])
      have hsH : Function.support (fun z => φ z * H z i) ⊆ K := by
        intro z hz
        by_contra hnotK
        have hφzero : φ z = 0 := by
          by_contra hφnz
          have hsub : Function.support φ ⊆ tsupport φ := subset_tsupport φ
          exact hnotK (hsub (show z ∈ Function.support φ from hφnz))
        exact hz (by simp [hφzero])
      have hGglob : Integrable (fun z => φ z * G z i) volume :=
        (integrableOn_iff_integrable_of_support_subset hsG).mp
          (hGonK.continuousOn_mul hφ.continuous.continuousOn hK)
      have hHglob : Integrable (fun z => φ z * H z i) volume :=
        (integrableOn_iff_integrable_of_support_subset hsH).mp
          (hHonK.continuousOn_mul hφ.continuous.continuousOn hK)
      have hGprod : IntegrableOn (fun z => φ z * G z i) D volume :=
        hGglob.mono_measure Measure.restrict_le_self
      have hHprod : IntegrableOn (fun z => φ z * H z i) D volume :=
        hHglob.mono_measure Measure.restrict_le_self
      have hGφ := hG.2.2.2.2 φ ⟨hφ, hφc⟩ hφD i
      have hHφ := hH.2.2.2.2 φ ⟨hφ, hφc⟩ hφD i
      have hEqG : (∫ z in D, φ z * G z i ∂volume) =
          -(∫ z in D, u z * spacetimeMomentumPartial φ i z ∂volume) := by
        have hcomm : (∫ z in D, G z i * φ z ∂volume) =
            ∫ z in D, φ z * G z i ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
        rw [hcomm] at hGφ
        linarith
      have hEqH : (∫ z in D, φ z * H z i ∂volume) =
          -(∫ z in D, u z * spacetimeMomentumPartial φ i z ∂volume) := by
        have hcomm : (∫ z in D, H z i * φ z ∂volume) =
            ∫ z in D, φ z * H z i ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
        rw [hcomm] at hHφ
        linarith
      have hZero : (∫ z in D, φ z * (G z i - H z i) ∂volume) = 0 := by
        have hfun : (fun z => φ z * (G z i - H z i)) =
            (fun z => φ z * G z i - φ z * H z i) := by
          funext z
          ring
        rw [hfun, integral_sub hGprod hHprod, hEqG, hEqH]
        ring
      have hglobal : (∫ z, φ z * (G z i - H z i) ∂volume) =
          ∫ z in D, φ z * (G z i - H z i) ∂volume := by
        let f : ℝ × Phase d → ℝ := fun z => φ z * (G z i - H z i)
        have hs : Function.support f ⊆ D := by
          intro z hz
          by_contra hnotD
          have hnotK : z ∉ K := fun hKz => hnotD (hKD hKz)
          have hφzero : φ z = 0 := by
            by_contra hφnz
            have hsub : Function.support φ ⊆ tsupport φ := subset_tsupport φ
            exact hnotK (hsub (show z ∈ Function.support φ from hφnz))
          exact hz (by simp [f, hφzero])
        have heq : f =ᵐ[volume] D.indicator f := by
          filter_upwards with z
          by_cases hz : z ∈ D
          · simp [hz, f]
          · have hnotK : z ∉ K := fun hKz => hz (hKD hKz)
            have hφzero : φ z = 0 := by
              by_contra hφnz
              have hsub : Function.support φ ⊆ tsupport φ := subset_tsupport φ
              exact hnotK (hsub (show z ∈ Function.support φ from hφnz))
            simp [hz, f, hφzero]
        change (∫ z, f z ∂volume) = ∫ z in D, f z ∂volume
        rw [← integral_indicator hD.measurableSet]
        exact integral_congr_ae heq
      rw [hglobal, hZero]
    have hzeroAE := hzero hzeroTests
    apply (ae_restrict_iff' hD.measurableSet).2
    filter_upwards [hzeroAE] with z hz
    intro hzD
    exact sub_eq_zero.mp (hz hzD)
  have hall : ∀ᵐ z ∂volume.restrict D, ∀ i, G z i = H z i :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with z hz
  ext i
  exact hz i

private theorem weakGradientTimeIntegral_eq {d : ℕ}
    (μ : Measure (Phase d)) (hμ : μ ≪ (volume : Measure (Phase d)))
    (T t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (_ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T)
    (G H : ℝ × Phase d → Pos d)
    (huniq : G =ᵐ[volume.restrict
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d)))] H) :
    ∀ᵐ x ∂μ,
      (∫ τ in Icc t₁ t₂, G (τ, x) ∂volume) =
        (∫ τ in Icc t₁ t₂, H (τ, x) ∂volume) := by
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hprod : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict
        (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))) := by
    change (volume.restrict (Ioo (0 : ℝ) T)).prod
      (volume : Measure (Phase d)) =
        (volume : Measure (ℝ × Phase d)).restrict
          (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d)))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have huniqProd : G =ᵐ[μt.prod (volume : Measure (Phase d))] H := by
    rw [hprod]
    exact huniq
  have hbadNull : (μt.prod (volume : Measure (Phase d)))
      {z : ℝ × Phase d | G z ≠ H z} = 0 := by
    exact ae_iff.mp huniqProd
  obtain ⟨M, hbadSub, hM, hMnull⟩ :=
    exists_measurable_superset_of_null hbadNull
  have hgoodProd : ∀ᵐ z ∂(μt.prod (volume : Measure (Phase d))), z ∉ M := by
    apply ae_iff.mpr
    simpa using hMnull
  have hgoodFibers : ∀ᵐ t ∂μt, ∀ᵐ x ∂(volume : Measure (Phase d)),
      (t, x) ∉ M :=
    (Measure.ae_prod_iff_ae_ae hM.compl).1 hgoodProd
  have hgoodSwap : ∀ᵐ x ∂(volume : Measure (Phase d)), ∀ᵐ t ∂μt,
      (t, x) ∉ M :=
    (Measure.ae_ae_comm (μ := μt) (ν := (volume : Measure (Phase d)))
      (p := fun t x => (t, x) ∉ M) hM.compl).1 hgoodFibers
  have hgoodμ : ∀ᵐ x ∂μ, ∀ᵐ t ∂μt, (t, x) ∉ M := hμ.ae_le hgoodSwap
  filter_upwards [hgoodμ] with x hx
  have heqTime : ∀ᵐ t ∂μt, G (t, x) = H (t, x) := by
    filter_upwards [hx] with t ht
    by_contra hne
    have hbad : (t, x) ∈ {z | G z ≠ H z} := by
      change G (t, x) ≠ H (t, x)
      exact hne
    exact ht (hbadSub hbad)
  have heqVol : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) T → G (t, x) = H (t, x) :=
    (ae_restrict_iff' measurableSet_Ioo).1 heqTime
  have heqInterval : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), G (t, x) = H (t, x) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [heqVol, volume.ae_ne t₁, volume.ae_ne t₂]
      with t ht hne₁ hne₂
    intro htIcc
    apply ht
    constructor
    · exact lt_of_le_of_lt ht₁ (lt_of_le_of_ne htIcc.1 (Ne.symm hne₁))
    · exact lt_of_lt_of_le (lt_of_le_of_ne htIcc.2 hne₂) ht₂
  exact integral_congr_ae heqInterval

private theorem gibbsAbsolutelyContinuous {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) :
    gibbs U ε ≪ (volume : Measure (Phase d)) := by
  rw [gibbs]
  exact withDensity_absolutelyContinuous volume _

private theorem volumeAbsolutelyContinuousGibbs {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hU : Standing U qa qb) (ε : ℝ) :
    (volume : Measure (Phase d)) ≪ gibbs U ε := by
  rw [gibbs]
  apply withDensity_absolutelyContinuous'
  · have hρ := gibbsDensityMeasurable U qa qb hU ε
    simpa [gibbsDensity] using hρ.aemeasurable
  · filter_upwards with x
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)

private theorem continuous_eq_zero_of_gibbs_ae_eq_zero {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (ε : ℝ)
    (f : Phase d → ℝ) (hf : Continuous f)
    (hzero : f =ᵐ[gibbs U ε] fun _ => 0) : ∀ x, f x = 0 := by
  have hvol := (volumeAbsolutelyContinuousGibbs U qa qb hU ε).ae_eq hzero
  have heq := (Continuous.ae_eq_iff_eq volume hf continuous_const).mp hvol
  exact fun x => congrFun heq x

private theorem gibbsAE_eq_volume {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hU : Standing U qa qb) (ε : ℝ) {α : Type*} {f g : Phase d → α} :
    f =ᵐ[gibbs U ε] g ↔ f =ᵐ[volume] g := by
  have hρmeas : Measurable
      (fun x : Phase d => ENNReal.ofReal (Real.exp (-ham U x / ε))) := by
    simpa [gibbsDensity] using gibbsDensityMeasurable U qa qb hU ε
  have hρpos : ∀ᵐ x ∂(volume : Measure (Phase d)),
      ENNReal.ofReal (Real.exp (-ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  change f =ᵐ[(volume : Measure (Phase d)).withDensity
      (fun x : Phase d => ENNReal.ofReal (Real.exp (-ham U x / ε)))] g ↔
    f =ᵐ[volume] g
  exact withDensity_ae_eq hρmeas.aemeasurable hρpos

private theorem frozenInitialTrace_volume {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hU : Standing U qa qb) (γ ε k : ℝ)
    (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    w 0 =ᵐ[volume] (Bᶜ).indicator (fun _ => (1 : ℝ)) :=
  (gibbsAE_eq_volume U qa qb hU ε).1 hw.init

private theorem killedTimeIntegral_eq_closedInterval {d : ℕ}
    (w : ℝ → Phase d → ℝ) (T : ℝ) (hT : 0 ≤ T) (x : Phase d) :
    killedTimeIntegral w T x = ∫ t in Icc (0 : ℝ) T, w t x ∂volume := by
  unfold killedTimeIntegral
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]

private theorem frozenInitialSourceReplacement {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hU : Standing U qa qb) (γ ε k T : ℝ)
    (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    (fun x => w 0 x - w T x -
      k * B.indicator (fun _ => (1 : ℝ)) x * killedTimeIntegral w T x) =ᵐ[volume]
    (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x - w T x -
      B.indicator (fun _ => k * killedTimeIntegral w T x) x) := by
  have hinit := frozenInitialTrace_volume U qa qb hU γ ε k B w hw
  filter_upwards [hinit] with x hx
  by_cases hBx : x ∈ B <;> simp [hBx, hx]

private theorem weakNegativeGeneratorEquation_ae_congr {d : ℕ}
    (direction : KineticOperatorDirection) (D : Set (Phase d))
    (U : Pos d → ℝ) (γ ε : ℝ) (u u' h h' : Phase d → ℝ)
    (hu : u =ᵐ[volume.restrict D] u') (hh : h =ᵐ[volume.restrict D] h') :
    WeakNegativeGeneratorEquationOn direction D U γ ε u h →
      WeakNegativeGeneratorEquationOn direction D U γ ε u' h' := by
  intro hstat
  refine ⟨hstat.1, LocallyIntegrableOn.congr hu hstat.2.1,
    LocallyIntegrableOn.congr hh hstat.2.2.1, ?_⟩
  intro φ hφ hφD
  calc
    (∫ x in D, u' x * (-phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume) =
        ∫ x in D, u x * (-phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      simp [hx]
    _ = ∫ x in D, h x * φ x ∂volume := hstat.2.2.2 φ hφ hφD
    _ = ∫ x in D, h' x * φ x ∂volume := by
      apply integral_congr_ae
      filter_upwards [hh] with x hx
      simp [hx]

private theorem finiteTimeCauchyEquationToPoisson {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k T : ℝ) (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w)
    (W : Phase d → ℝ) (hW : W =ᵐ[volume] killedTimeIntegral w T)
    (hstat : WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε W
      (fun x => w 0 x - w T x -
        k * B.indicator (fun _ => (1 : ℝ)) x * W x)) :
    WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε
      (killedTimeIntegral w T)
      (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x - w T x -
        B.indicator (fun _ => k * killedTimeIntegral w T x) x) := by
  have hW' : W =ᵐ[volume.restrict (Set.univ : Set (Phase d))]
      killedTimeIntegral w T := by simpa using hW
  have hsourceW : (fun x => w 0 x - w T x -
      k * B.indicator (fun _ => (1 : ℝ)) x * W x) =ᵐ[volume]
      (fun x => w 0 x - w T x -
        k * B.indicator (fun _ => (1 : ℝ)) x * killedTimeIntegral w T x) := by
    filter_upwards [hW] with x hx
    rw [hx]
  have hsourceInit := frozenInitialSourceReplacement U qa qb hU γ ε k T B w hw
  have hsource : (fun x => w 0 x - w T x -
      k * B.indicator (fun _ => (1 : ℝ)) x * W x) =ᵐ[
        volume.restrict (Set.univ : Set (Phase d))]
      (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x - w T x -
        B.indicator (fun _ => k * killedTimeIntegral w T x) x) := by
    have hsource' := hsourceW.trans hsourceInit
    simpa using hsource'
  exact weakNegativeGeneratorEquation_ae_congr .forward Set.univ U γ ε W
    (killedTimeIntegral w T)
    (fun x => w 0 x - w T x - k * B.indicator (fun _ => (1 : ℝ)) x * W x)
    (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x - w T x -
      B.indicator (fun _ => k * killedTimeIntegral w T x) x)
    hW' hsource hstat

private theorem weakMomentumGradientOn_ae_congr {d : ℕ}
    (D : Set (Phase d)) (u u' : Phase d → ℝ) (G G' : Phase d → Pos d)
    (hu : u =ᵐ[volume.restrict D] u') (hG : G =ᵐ[volume.restrict D] G')
    (hweak : HasWeakMomentumGradientOn D u G) :
    HasWeakMomentumGradientOn D u' G' := by
  refine ⟨hweak.1, hweak.2.1.congr hG, ?_, ?_, ?_⟩
  · intro K hK hKD
    have huK : u =ᵐ[volume.restrict K] u' := by
      simpa [Measure.restrict_restrict_of_subset hKD] using hu.restrict (s := K)
    exact (memLp_congr_ae huK).1 (hweak.2.2.1 K hK hKD)
  · intro K hK hKD
    have hGK : G =ᵐ[volume.restrict K] G' := by
      simpa [Measure.restrict_restrict_of_subset hKD] using hG.restrict (s := K)
    exact (memLp_congr_ae hGK).1 (hweak.2.2.2.1 K hK hKD)
  · intro φ hφ hφD i
    calc
      (∫ x in D, u' x * phaseMomentumPartial φ i x ∂volume) =
          ∫ x in D, u x * phaseMomentumPartial φ i x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        simp [hx]
      _ = -∫ x in D, G x i * φ x ∂volume := hweak.2.2.2.2 φ hφ hφD i
      _ = -∫ x in D, G' x i * φ x ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hG] with x hx
        simp [hx]

private theorem weakGradientTimeIntegral_eq_gibbs {d : ℕ}
    (U : Pos d → ℝ) (ε T t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T)
    (u : ℝ × Phase d → ℝ) (G H : ℝ × Phase d → Pos d)
    (hG : HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))) u G)
    (hH : HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))) u H) :
    ∀ᵐ x ∂gibbs U ε,
      (∫ τ in Icc t₁ t₂, G (τ, x) ∂volume) =
        (∫ τ in Icc t₁ t₂, H (τ, x) ∂volume) := by
  apply weakGradientTimeIntegral_eq (gibbs U ε) (gibbsAbsolutelyContinuous U ε)
    T t₁ t₂ ht₁ ht₁₂ ht₂ G H
  exact weakSpacetimeGradientUnique
    (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d)))
    (isOpen_Ioo.prod isOpen_univ) u G H hG hH

private theorem frozenIntegratedGradient_fromCauchyIntegral {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε T : ℝ) (hT : 0 < T) (B : Set (Phase d)) (k : ℝ)
    (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w)
    (W : Phase d → ℝ)
    (hW : W =ᵐ[volume] killedTimeIntegral w T)
    (G_u : ℝ × Phase d → Pos d)
    (hG_u : HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d))) (Function.uncurry w) G_u)
    (hG_frozen : HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase d)))
      (Function.uncurry w) (Function.uncurry (Classical.choose hw.grad)))
    (G_W : Phase d → Pos d)
    (hG_W : HasWeakMomentumGradientOn Set.univ W G_W)
    (hG_W_mem : MemLp G_W (2 : ℝ≥0∞) (gibbs U ε))
    (hG_W_eq : G_W =ᵐ[gibbs U ε]
      (fun x => ∫ τ in Icc (0 : ℝ) T, G_u (τ, x) ∂volume)) :
    HasWeakMomentumGradientOn Set.univ (killedTimeIntegral w T)
      (fun x => ∫ τ in Icc (0 : ℝ) T, Classical.choose hw.grad τ x ∂volume) ∧
      MemLp (fun x => ∫ τ in Icc (0 : ℝ) T,
        Classical.choose hw.grad τ x ∂volume) (2 : ℝ≥0∞) (gibbs U ε) := by
  let G_target : Phase d → Pos d :=
    fun x => ∫ τ in Icc (0 : ℝ) T, Classical.choose hw.grad τ x ∂volume
  have htime := weakGradientTimeIntegral_eq_gibbs U ε T 0 T
    (le_rfl) hT le_rfl (Function.uncurry w) G_u
    (Function.uncurry (Classical.choose hw.grad)) hG_u hG_frozen
  have hGWtarget : G_W =ᵐ[gibbs U ε] G_target := by
    exact hG_W_eq.trans htime
  have hGWtargetVol : G_W =ᵐ[volume] G_target :=
    (gibbsAE_eq_volume U qa qb hU ε).1 hGWtarget
  have hW' : W =ᵐ[volume.restrict (Set.univ : Set (Phase d))]
      killedTimeIntegral w T := by simpa using hW
  have hGWtarget' : G_W =ᵐ[volume.restrict (Set.univ : Set (Phase d))]
      G_target := by simpa using hGWtargetVol
  refine ⟨weakMomentumGradientOn_ae_congr Set.univ W
      (killedTimeIntegral w T) G_W G_target hW' hGWtarget' hG_W, ?_⟩
  exact (memLp_congr_ae hGWtarget).1 hG_W_mem

private theorem killedTimeIntegral_continuous {d : ℕ}
    (U : Pos d → ℝ) (γ ε k T : ℝ) (B : Set (Phase d))
    (w : ℝ → Phase d → ℝ) (hw : IsPenalizedSolution U γ ε B k w)
    (hT : 0 < T) : Continuous (killedTimeIntegral w T) := by
  obtain ⟨C, hC⟩ := hw.bdd
  change Continuous (fun x => ∫ t in (0 : ℝ)..T, w t x)
  apply intervalIntegral.continuous_of_dominated_interval
  · intro x
    have hm : Measurable (fun t : ℝ => w t x) := by
      have hmap : Measurable (fun t : ℝ => (t, x)) :=
        measurable_id.prodMk measurable_const
      convert hw.meas.comp hmap using 1; funext t; rfl
    exact hm.aestronglyMeasurable
  · intro x
    filter_upwards with t
    intro ht
    rw [uIoc_of_le hT.le] at ht
    change ‖w t x‖ ≤ C
    rw [Real.norm_eq_abs]
    exact hC t ht.1.le x
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne (0 : ℝ)] with t ht0 ht
    rw [uIoc_of_le hT.le] at ht
    have htpos : 0 < t := ht.1
    have hcomp := hw.cont.comp_continuous
      (Continuous.prodMk_right t)
      (by intro x; exact ⟨htpos, mem_univ x⟩)
    change Continuous (fun x : Phase d => w t x) at hcomp
    exact hcomp

private theorem killedTimeIntegral_bounds_ae {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (_hU : Standing U qa qb)
    (γ ε k T : ℝ) (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) (_hε : 0 < ε) (hT : 0 < T)
    (hSlice : ∀ᵐ x ∂gibbs U ε,
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ w t x ∧ w t x ≤ 1) :
    ∀ᵐ x ∂gibbs U ε,
      0 ≤ killedTimeIntegral w T x ∧ killedTimeIntegral w T x ≤ T := by
  have hInt : ∀ᵐ x ∂gibbs U ε,
      0 ≤ killedTimeIntegral w T x ∧ killedTimeIntegral w T x ≤ T := by
    filter_upwards [hSlice] with x hx
    have htimeVol : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) T →
        0 ≤ w t x ∧ w t x ≤ 1 :=
      (ae_restrict_iff' measurableSet_Ioo).1 hx
    have htimeIcc : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        0 ≤ w t x ∧ w t x ≤ 1 := by
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards [htimeVol, volume.ae_ne (0 : ℝ), volume.ae_ne T]
        with t ht hn0 hnT
      intro htIcc
      apply ht
      constructor
      · exact lt_of_le_of_ne htIcc.1 (Ne.symm hn0)
      · exact lt_of_le_of_ne htIcc.2 hnT
    have htimeLower : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun t => w t x := by
      filter_upwards [htimeIcc] with t ht
      exact ht.1
    have hnonneg : 0 ≤ killedTimeIntegral w T x := by
      change 0 ≤ ∫ t in (0 : ℝ)..T, w t x ∂volume
      exact intervalIntegral.integral_nonneg_of_ae_restrict hT.le htimeLower
    obtain ⟨C, hC⟩ := hw.bdd
    have hwInt : IntervalIntegrable (fun t => w t x) volume 0 T := by
      have hm : Measurable (fun t : ℝ => w t x) := by
        have hmap : Measurable (fun t : ℝ => (t, x)) :=
          measurable_id.prodMk measurable_const
        convert hw.meas.comp hmap using 1; funext t; rfl
      have hIoc : IntegrableOn (fun t => w t x) (Ioc (0 : ℝ) T) volume :=
        IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable.restrict C
          (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => by
            rw [Real.norm_eq_abs]
            exact hC t ht.1.le x))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hIoc
    have htimeUpper : (fun t => w t x) ≤ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun _ => 1 := by
      filter_upwards [htimeIcc] with t ht
      exact ht.2
    have hupper : killedTimeIntegral w T x ≤ T := by
      change (∫ t in (0 : ℝ)..T, w t x ∂volume) ≤ T
      calc
        (∫ t in (0 : ℝ)..T, w t x ∂volume) ≤ ∫ t in (0 : ℝ)..T, (1 : ℝ) ∂volume :=
          intervalIntegral.integral_mono_ae_restrict hT.le hwInt intervalIntegrable_const
            htimeUpper
        _ = T := by simp
    exact ⟨hnonneg, hupper⟩
  exact hInt

private theorem killedTimeIntegral_bounds_of_ae {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k T : ℝ) (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) (_hε : 0 < ε) (hT : 0 < T)
    (hInt : ∀ᵐ x ∂gibbs U ε,
      0 ≤ killedTimeIntegral w T x ∧ killedTimeIntegral w T x ≤ T) :
    ∀ x, 0 ≤ killedTimeIntegral w T x ∧ killedTimeIntegral w T x ≤ T := by
  have hcont := killedTimeIntegral_continuous U γ ε k T B w hw hT
  have hLowerG : (fun x : Phase d => max (-killedTimeIntegral w T x) 0) =ᵐ[gibbs U ε]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hInt] with x hx
    simp [max_eq_right (show -killedTimeIntegral w T x ≤ 0 by linarith [hx.1])]
  have hLowerEq : ∀ x : Phase d, max (-killedTimeIntegral w T x) 0 = 0 :=
    continuous_eq_zero_of_gibbs_ae_eq_zero U qa qb hU ε _
      (continuous_max.comp ((continuous_neg.comp hcont).prodMk continuous_const)) hLowerG
  have hUpperG : (fun x : Phase d => max (killedTimeIntegral w T x - T) 0) =ᵐ[gibbs U ε]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hInt] with x hx
    simp [max_eq_right (show killedTimeIntegral w T x - T ≤ 0 by linarith [hx.2])]
  have hUpperEq : ∀ x : Phase d, max (killedTimeIntegral w T x - T) 0 = 0 :=
    continuous_eq_zero_of_gibbs_ae_eq_zero U qa qb hU ε _
      (continuous_max.comp ((hcont.sub continuous_const).prodMk continuous_const)) hUpperG
  intro x
  constructor
  · have hx := hLowerEq x
    have := (max_le_iff.mp (le_of_eq hx)).1
    linarith
  · have hx := hUpperEq x
    have := (max_le_iff.mp (le_of_eq hx)).1
    linarith

private theorem killedTimeIntegral_bounds_of_sliceBounds {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k T : ℝ) (B : Set (Phase d)) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) (hε : 0 < ε) (hT : 0 < T)
    (hSlice : ∀ᵐ x ∂gibbs U ε,
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ w t x ∧ w t x ≤ 1) :
    ∀ x, 0 ≤ killedTimeIntegral w T x ∧ killedTimeIntegral w T x ≤ T := by
  exact killedTimeIntegral_bounds_of_ae U qa qb hU γ ε k T B w hw hε hT
    (killedTimeIntegral_bounds_ae U qa qb hU γ ε k T B w hw hε hT hSlice)

private theorem killedTimeIntegral_bounds_of_frozen {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ ε k lam T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hk : 0 < k) (hT : 0 < T) (B : Set (Phase d))
    (hB : IsTerminal U lam qb B) (w : ℝ → Phase d → ℝ)
    (hw : IsPenalizedSolution U γ ε B k w) :
    ∀ x, 0 ≤ killedTimeIntegral w T x ∧ killedTimeIntegral w T x ≤ T := by
  have hLower := frozenNonnegativeSlices U qa qb hU γ ε k lam T
    hγ hε hk hT B hB w hw
  have hUpper := frozenUnitUpperSlices U qa qb hU γ ε k lam T
    hγ hε hk hT B hB w hw
  have hBounds (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      ∀ᵐ x ∂gibbs U ε, 0 ≤ w t x ∧ w t x ≤ 1 := by
    have htcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    filter_upwards [hLower t htcc, hUpper t htcc] with x hxlo hxhi
    exact ⟨hxlo, hxhi⟩
  have htime : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ᵐ x ∂gibbs U ε, 0 ≤ w t x ∧ w t x ≤ 1 := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards with t ht
    exact hBounds t ht
  have hmeasw : Measurable (fun z : ℝ × Phase d => w z.1 z.2) := by
    convert hw.meas using 1
    rfl
  have hset : MeasurableSet
      {z : ℝ × Phase d | 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1} := by
    exact (measurableSet_Ici.preimage hmeasw).inter
      (measurableSet_Iic.preimage hmeasw)
  have hSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  let : SFinite (gibbs U ε) := hSFinite
  have hSlice := (Measure.ae_ae_comm
    (μ := volume.restrict (Ioo (0 : ℝ) T)) (ν := gibbs U ε)
    (p := fun t x => 0 ≤ w t x ∧ w t x ≤ 1) hset).mp htime
  exact killedTimeIntegral_bounds_of_sliceBounds U qa qb hU γ ε k T B w hw
    hε hT hSlice

/-- The complete pointwise occupation-range conjunct of the unchanged Assembly target.
This uses the direct finite-strip Cauchy comparison proof above, including both the zero
subsolution and constant-one supersolution comparisons. -/
private theorem penaltyTruncatedPoisson_pointwiseRange {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ : ℝ) (hγ : 0 < γ) (lam : ℝ)
    (_hlevel : GKEK.IsLevel U qa qb lam) (B : Set (Phase d))
    (hB : IsTerminal U lam qb B) (ε : ℝ) (hε : 0 < ε)
    (w : ℝ → ℝ → ℝ → Phase d → ℝ) (k : ℝ) (hk : 0 < k)
    (T : ℝ) (hT : 0 < T)
    (hw : IsPenalizedSolution U γ ε B k (w ε k)) :
    let u := killedTimeIntegral (w ε k) T
    ∀ x, 0 ≤ u x ∧ u x ≤ T := by
  dsimp only
  exact killedTimeIntegral_bounds_of_frozen U qa qb hU γ ε k lam T
    hγ hε hk hT B hB (w ε k) hw

set_option linter.style.haveILetI false in
/-- Equation (eq:ek-penalty-truncated-poisson). For one penalized solution `w ε k` at a fixed
positive rate `k` and horizon `T`, the time integral `u = ∫₀ᵀ w ε k` takes values in `[0, T]`, has
the weak momentum gradient `∫₀ᵀ ∇ₚ w` in `L²(μ_ε)`, and solves the global truncated Poisson equation
with the killing term. -/
theorem penaltyTruncatedPoisson {d : ℕ}
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (γ : ℝ) (hγ : 0 < γ) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (ε : ℝ) (hε : 0 < ε)
    (w : ℝ → ℝ → ℝ → Phase d → ℝ) (k : ℝ) (hk : 0 < k)
    (T : ℝ) (hT : 0 < T)
    (hw : IsPenalizedSolution U γ ε B k (w ε k)) :
    let u := killedTimeIntegral (w ε k) T
    let G : Phase d → Pos d := fun x =>
      ∫ t in Icc (0 : ℝ) T, Classical.choose hw.grad t x
    (∀ x, 0 ≤ u x ∧ u x ≤ T) ∧
      HasWeakMomentumGradientOn Set.univ u G ∧
      MemLp G 2 (GKEK.gibbs U ε) ∧
      WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u
        (fun x => (Bᶜ).indicator (fun _ => 1) x - w ε k T x -
          B.indicator (fun _ => k * u x) x) := by
  classical
  let u : Phase d → ℝ := killedTimeIntegral (w ε k) T
  let G : Phase d → Pos d := fun x =>
    ∫ t in Icc (0 : ℝ) T, Classical.choose hw.grad t x
  let f : Phase d → ℝ := fun x => Bᶜ.indicator (fun _ => (1 : ℝ)) x
  let g : ℝ × Phase d → ℝ := fun _ => 0
  let κ : Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let W : Phase d → ℝ := fun x => ∫ τ in Icc (0 : ℝ) T, (w ε k) τ x ∂volume
  letI : IsFiniteMeasure (gibbs U ε) := (finiteMassAndBounds U qa qb hU ε hε).1
  have hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q :=
    standingConfined U qa qb hU
  have hCauchy := frozenKineticCauchySolution U qa qb hU hConf γ ε hγ hε
    k hk B
    (terminalMeasurableSet U lam qb B hB) (w ε k) hw
  have hTime := GKEK.Internal.Wells.cauchy_time_integral .forward U hU.lip hU.nonneg hConf
    γ ε T hγ hε hT f g κ (w ε k) hCauchy 0 T le_rfl hT le_rfl
  obtain ⟨hWstat, G_u, hG_u_mem, hG_u_weak, G_W, hG_W_mem,
      hG_W_weak, hG_W_eq, _hEnergy⟩ := hTime
  have hW : W =ᵐ[volume] u := by
    filter_upwards with x
    exact (killedTimeIntegral_eq_closedInterval (w ε k) T hT.le x).symm
  have hStat : WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε W
      (fun x => (w ε k) 0 x - (w ε k) T x -
        k * B.indicator (fun _ => (1 : ℝ)) x * W x) := by
    simpa [W, f, g, κ, mul_assoc] using hWstat
  have hEquation := finiteTimeCauchyEquationToPoisson
    U qa qb hU γ ε k T B (w ε k) hw W hW hStat
  have hG_frozen := frozenWeakGradientOnFiniteStrip U qa qb hU γ ε T k hε hT
    B (w ε k) hw
  have hIntegratedGradient := frozenIntegratedGradient_fromCauchyIntegral
    U qa qb hU γ ε T hT B k (w ε k) hw W hW G_u hG_u_weak hG_frozen
    G_W hG_W_weak hG_W_mem hG_W_eq
  have hRange := penaltyTruncatedPoisson_pointwiseRange U qa qb hU γ hγ lam
    hlevel B hB ε hε w k hk T hT hw
  dsimp [u, G]
  exact ⟨hRange, hIntegratedGradient.1, hIntegratedGradient.2, hEquation⟩

end GKEK.Internal.Assembly
