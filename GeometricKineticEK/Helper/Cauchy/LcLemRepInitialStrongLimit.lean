/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqEnergy
public import GeometricKineticEK.Helper.Cauchy.LcLemRepAllTimeWeakRepresentative
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Strong initial convergence of the Lions representative -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsInitialStrongGibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono (μ := (volume : Measure (Phase d)))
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
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

set_option linter.style.haveILetI false in
private theorem lionsInitialStrongIntegralSqEqNormSq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : MemLp f 2 μ) : (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  letI instCauchyInitialStrongL2InnerProductSpace : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    L2.innerProductSpace
  calc
    ∫ x, f x ^ 2 ∂μ = ∫ x, ‖(hf.toLp f) x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [← hx]
      simp
    _ = ∫ x, inner ℝ ((hf.toLp f) x) ((hf.toLp f) x) ∂μ := by
      congr 1
      funext x
      simp
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := by rw [L2.inner_def]
    _ = ‖hf.toLp f‖ ^ 2 := real_inner_self_eq_norm_sq _

private theorem lionsInitialStrongGBound {d : ℕ} (U : Pos d → ℝ)
    (ε T : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      |g z| ≤ (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
  let ν : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hνeq : ν = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [ν]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hgν : MemLp g ⊤ ν := by
    simpa [GKEK.EssentiallyBoundedOn, hνeq] using hdata.2.1
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsInitialStrongGibbsLeVolume U ε hε hU0
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hboundν : ∀ᵐ z ∂ν,
      |g z| ≤ (eLpNorm g ⊤ ν).toReal := by
    filter_upwards [ae_le_lpNorm_exponent_top hgν] with z hz
    simpa [Real.norm_eq_abs, lpNorm] using hz
  have hboundμ : ∀ᵐ z ∂μ, |g z| ≤ (eLpNorm g ⊤ ν).toReal :=
    ae_mono hμν hboundν
  simpa [μ, ν] using hboundμ

private theorem lionsInitialStrongExistsNear {T : ℝ} (hT : 0 < T) (S₀ : Set ℝ)
    (_hSsub : S₀ ⊆ Ioo 0 T) (hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {η : ℝ} (hη : 0 < η) :
    ∃ s ∈ S₀, |s - t| < η := by
  let δ : ℝ := min (η / 2) (T / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  let a : ℝ := max 0 (t - δ)
  let b : ℝ := min T (t + δ)
  have hab : a < b := by
    dsimp [a, b]
    apply max_lt_iff.mpr
    constructor
    · exact lt_min_iff.mpr ⟨hT, by linarith [ht.1, hδ]⟩
    · exact lt_min_iff.mpr ⟨by linarith [ht.2, hδ], by linarith [hδ]⟩
  have hJsubset : Ioo a b ⊆ Ioo 0 T := by
    intro x hx
    constructor
    · have ha : 0 ≤ a := le_max_left _ _
      linarith [hx.1]
    · have hb : b ≤ T := min_le_left _ _
      linarith [hx.2]
  have hdist : ∀ x ∈ Ioo a b, |x - t| < η := by
    intro x hx
    rcases hx with ⟨hax, hxb⟩
    have ha : t - δ ≤ a := le_max_right _ _
    have hb : b ≤ t + δ := min_le_right _ _
    have hdt : δ ≤ η / 2 := min_le_left _ _
    have hleft : -η < x - t := by linarith [hax, ha, hdt, hη]
    have hright : x - t < η := by linarith [hxb, hb, hdt, hη]
    exact abs_lt.mpr ⟨hleft, hright⟩
  by_contra h
  have hdisj : Ioo a b ⊆ S₀ᶜ := by
    intro s hs hsS
    exact h ⟨s, hsS, hdist s hs⟩
  have hmeasure : (volume.restrict (Ioo 0 T)) (Ioo a b) = volume (Ioo a b) := by
    rw [Measure.restrict_apply (measurableSet_Ioo : MeasurableSet (Ioo a b))]
    congr 1
    ext x
    simp only [mem_inter_iff]
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, hJsubset hx⟩
  have hpos : 0 < volume (Ioo a b) := (Measure.measure_Ioo_pos (μ := volume)).2 hab
  have hle : (volume.restrict (Ioo 0 T)) (Ioo a b) ≤
      (volume.restrict (Ioo 0 T)) S₀ᶜ := measure_mono hdisj
  rw [hSfull, hmeasure] at hle
  exact (not_le_of_gt hpos) hle

private theorem lionsInitialStrongGoodSequence {T : ℝ} (hT : 0 < T)
    (S₀ : Set ℝ) (hSsub : S₀ ⊆ Ioo 0 T)
    (hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ S₀) ∧ Tendsto s atTop (𝓝 t) := by
  have hclosure : t ∈ closure S₀ := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨s, hs, hdist⟩ := lionsInitialStrongExistsNear hT S₀ hSsub hSfull ht hη
    exact ⟨s, hs, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩
  obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.mp hclosure
  exact ⟨s, hs, hst⟩

set_option linter.style.haveILetI false in
private theorem lionsInitialStrongInnerPairing {d : ℕ} (μ : Measure (Phase d))
    (a b : Lp ℝ 2 μ) : inner ℝ a b = ∫ x, a x * b x ∂μ := by
  letI instCauchyInitialStrongL2InnerProductSpace : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    L2.innerProductSpace
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [mul_comm]

set_option linter.style.haveILetI false in
private theorem lionsInitialStrongSourceBound {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hbound : ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume) ≤
      t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
        ((eLpNorm f ⊤ volume).toReal + T *
          (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) *
        (GKEK.gibbsTotalMass U ε).toReal := by
  let ν : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let μt : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 t)).prod (GKEK.gibbs U ε)
  let M : ℝ := (eLpNorm f ⊤ volume).toReal
  let S : ℝ := (eLpNorm g ⊤ ν).toReal
  let C : ℝ := S * (M + T * S)
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsInitialStrongGibbsLeVolume U ε hε hU0
  have hGibbsMassFinite : GKEK.gibbsTotalMass U ε < ⊤ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI instCauchyInitialStrongGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    ⟨by simpa [GKEK.gibbsTotalMass] using hGibbsMassFinite⟩
  letI instCauchyInitialStrongTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyInitialStrongProductFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hνeq : ν = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [ν]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hgν : MemLp g ⊤ ν := by
    simpa [GKEK.EssentiallyBoundedOn, hνeq] using hdata.2.1
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hgBound : ∀ᵐ z ∂μ, |g z| ≤ S := by
    simpa [S, ν] using lionsInitialStrongGBound U ε T hε hU0 f g κ hdata
  have huBound : ∀ᵐ z ∂μ, |u z.1 z.2| ≤ M + z.1 * S := by
    have huν : ∀ᵐ z ∂ν, |u z.1 z.2| ≤ M + z.1 * S := by
      simpa [M, S, ν, hνeq] using hbound
    exact ae_mono hμν huν
  have htime : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_preimage measurable_fst measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Filter.Eventually.of_forall fun _ => hs
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let q : ℝ × Phase d → ℝ := fun z => g z * u z.1 z.2
  have hqBound : ∀ᵐ z ∂μ, |q z| ≤ C := by
    filter_upwards [hgBound, huBound, htime] with z hg hu ht
    have hzT : z.1 ≤ T := le_of_lt ht.2
    dsimp [q, C, M, S] at *
    rw [abs_mul]
    calc
      |g z| * |u z.1 z.2| ≤
          (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
            ((eLpNorm f ⊤ volume).toReal + z.1 *
              (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) :=
        mul_le_mul hg hu (abs_nonneg _) (by positivity)
      _ ≤ (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
            ((eLpNorm f ⊤ volume).toReal + T *
              (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) := by
        gcongr
  have hqAEM : AEStronglyMeasurable q μ := by
    have hgμ : MemLp g ⊤ μ := MemLp.mono_measure hμν hgν
    apply hgμ.aestronglyMeasurable.mul
    exact hgraph.choose_spec.1.aestronglyMeasurable
  have hqInt : Integrable q μ := by
    apply Integrable.mono' (integrable_const C) hqAEM
    filter_upwards [hqBound] with z hz
    simpa [q, Real.norm_eq_abs, abs_of_nonneg hC] using hz
  have htimeSubset : Ioo 0 t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hμtμ : μt ≤ μ := by
    dsimp [μt, μ]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htimeSubset) le_rfl
  have hqIntT : Integrable q μt := hqInt.mono_measure hμtμ
  have hqUpper : ∀ᵐ z ∂μt, q z ≤ C := by
    filter_upwards [ae_mono hμtμ hqBound] with z hz
    exact (abs_le.mp hz).2
  have hqIntegralUpper : (∫ z, q z ∂μt) ≤ C * (μt Set.univ).toReal := by
    calc
      (∫ z, q z ∂μt) ≤ ∫ z, C ∂μt :=
        integral_mono_ae hqIntT (integrable_const C) hqUpper
      _ = C * (μt Set.univ).toReal := by
        rw [integral_const, Measure.real_def]
        simp only [smul_eq_mul]
        ring
  have hsourceEq :
      (∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, q z ∂μt := by
    symm
    simpa [q, μt] using (integral_prod q hqIntT)
  have htimeMass : (volume.restrict (Ioo 0 t)) Set.univ = ENNReal.ofReal t := by
    rw [Measure.restrict_apply_univ]
    simp [Real.volume_Ioo]
  have hprodMass : μt Set.univ = ENNReal.ofReal t * GKEK.gibbsTotalMass U ε := by
    simp [μt, Measure.prod_apply, htimeMass, GKEK.gibbsTotalMass, mul_comm]
  have hprodMassToReal : (μt Set.univ).toReal = t * (GKEK.gibbsTotalMass U ε).toReal := by
    rw [hprodMass, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1]
  calc
    (∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume)
        = ∫ z, q z ∂μt := hsourceEq
    _ ≤ C * (μt Set.univ).toReal := hqIntegralUpper
    _ = t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
          ((eLpNorm f ⊤ volume).toReal + T *
            (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) *
          (GKEK.gibbsTotalMass U ε).toReal := by
      dsimp [C, S, M]
      rw [hprodMassToReal]
      ring


set_option linter.style.haveILetI false in
/-- The initial strong limit step in the proof of the weakly continuous representative with strong
initial trace, with the energy argument. -/
theorem lionsInitialStrongLimit {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (uRep : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ uRep)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T uRep)
    (hweakCont : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T uRep)
    (htrace : uRep 0 =ᵐ[GKEK.gibbs U ε] f)
    (hbound : ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      |uRep z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) :
    (∀ t, t ∈ Icc 0 T →
      (eLpNorm (uRep t) 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
        (eLpNorm f 2 (GKEK.gibbs U ε)).toReal ^ 2 +
          2 * t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
            ((eLpNorm f ⊤ volume).toReal +
              T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) *
            (GKEK.gibbsTotalMass U ε).toReal) ∧
    Tendsto (fun t : ℝ =>
      eLpNorm (fun x => uRep t x - f x) 2 (GKEK.gibbs U ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let M : ℝ := (eLpNorm f ⊤ volume).toReal
  let S : ℝ := (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  let Z : ℝ := (GKEK.gibbsTotalMass U ε).toReal
  let E₀ : ℝ := (eLpNorm f 2 μ).toReal ^ 2
  let D : ℝ := 2 * S * (M + T * S) * Z
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsInitialStrongGibbsLeVolume U ε hε hU0
  have hMassFinite : GKEK.gibbsTotalMass U ε < ⊤ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI instCauchyInitialStrongLimitGibbsFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, GKEK.gibbsTotalMass] using hMassFinite
  letI instCauchyInitialStrongLimitL2InnerProductSpace : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    L2.innerProductSpace
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmem0 : MemLp (uRep 0) 2 μ := hweakCont.1 0 ⟨le_rfl, hT.le⟩
  have hfMem : MemLp f 2 μ := MemLp.ae_eq htrace hmem0
  have hEnergy := lionsEnergyIdentity hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ uRep hdata hgraph hweak
  obtain ⟨G, hG, hEnergyAE⟩ := hEnergy
  have hKappaGibbs : ∀ᵐ x ∂μ, 0 ≤ κ x := by
    exact ae_mono hGibbsLe hdata.2.2.2
  have hEnergyBoundAE : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (eLpNorm (uRep t) 2 μ).toReal ^ 2 ≤ E₀ + D * t := by
    filter_upwards [hEnergyAE, ae_restrict_mem measurableSet_Ioo] with t hEq ht
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have huMem : MemLp (uRep t) 2 μ := hweakCont.1 t htIcc
    have huSq : (∫ x, (uRep t x) ^ 2 ∂μ) =
        (eLpNorm (uRep t) 2 μ).toReal ^ 2 := by
      rw [lionsInitialStrongIntegralSqEqNormSq μ huMem, Lp.norm_toLp]
    have hfSq : (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
      rw [lionsInitialStrongIntegralSqEqNormSq μ hfMem, Lp.norm_toLp]
    have hSource := lionsInitialStrongSourceBound hd U ε T hε hT hLip hU0
      hConf f g κ uRep hdata hgraph hbound t htIcc
    have hDiss : 0 ≤ ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂μ +
          ∫ x, κ x * (uRep s x) ^ 2 ∂μ) ∂volume := by
      apply integral_nonneg
      intro s
      apply add_nonneg
      · exact mul_nonneg (mul_nonneg hγ.le hε.le)
          (integral_nonneg fun x => sq_nonneg ‖G (s, x)‖)
      · apply integral_nonneg_of_ae
        filter_upwards [hKappaGibbs] with x hx
        exact mul_nonneg hx (sq_nonneg (uRep s x))
    rw [huSq, hfSq] at hEq
    dsimp [E₀, D, M, S, Z] at hSource ⊢
    nlinarith [hDiss, hSource]
  have hPointwise : ∀ t, t ∈ Icc 0 T →
      (eLpNorm (uRep t) 2 μ).toReal ^ 2 ≤ E₀ + D * t := by
    intro t ht
    let S₀ : Set ℝ := {s | s ∈ Ioo 0 T ∧
      (eLpNorm (uRep s) 2 μ).toReal ^ 2 ≤ E₀ + D * s}
    have hSae : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), s ∈ S₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hEnergyBoundAE] with s hs hineq
      exact ⟨hs, hineq⟩
    have hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0 := by
      rw [Set.compl_def]
      exact ae_iff.mp hSae
    have hSsub : S₀ ⊆ Ioo 0 T := fun _ hs => hs.1
    obtain ⟨seq, hseqS, hseqTend⟩ :=
      lionsInitialStrongGoodSequence hT S₀ hSsub hSfull ht
    have hseqIcc : ∀ n, seq n ∈ Icc 0 T := by
      intro n
      rcases hseqS n with ⟨hs, _⟩
      exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    let v : Lp ℝ 2 μ := (hweakCont.1 t ht).toLp (uRep t)
    let vSeq : ℕ → Lp ℝ 2 μ := fun n =>
      (hweakCont.1 (seq n) (hseqIcc n)).toLp (uRep (seq n))
    have hnormV : ‖v‖ ^ 2 = (eLpNorm (uRep t) 2 μ).toReal ^ 2 := by
      dsimp [v]
      rw [Lp.norm_toLp]
    have hseqNormBound (n : ℕ) :
        ‖vSeq n‖ ^ 2 ≤ E₀ + D * seq n := by
      have hs := (hseqS n).2
      have hnorm := Lp.norm_toLp (uRep (seq n))
        (hweakCont.1 (seq n) (hseqIcc n))
      rw [← hnorm] at hs
      simpa [vSeq, E₀, D, M, S, Z, μ] using hs
    have hBnonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ E₀ + D * s := by
      dsimp [E₀]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hD hs)
    have hseqNormBoundSqrt (n : ℕ) :
        ‖vSeq n‖ ≤ Real.sqrt (E₀ + D * seq n) := by
      have hB := hBnonneg (seq n) (le_of_lt (hseqS n).1.1)
      have hsqrt : Real.sqrt (E₀ + D * seq n) ^ 2 = E₀ + D * seq n :=
        Real.sq_sqrt hB
      by_contra hn
      have hlt : Real.sqrt (E₀ + D * seq n) < ‖vSeq n‖ := lt_of_not_ge hn
      have hvpos : 0 < ‖vSeq n‖ :=
        lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
      have hsumpos : 0 < ‖vSeq n‖ + Real.sqrt (E₀ + D * seq n) :=
        add_pos_of_pos_of_nonneg hvpos (Real.sqrt_nonneg _)
      have hprod : 0 < (‖vSeq n‖ - Real.sqrt (E₀ + D * seq n)) *
          (‖vSeq n‖ + Real.sqrt (E₀ + D * seq n)) :=
        mul_pos (sub_pos.mpr hlt) hsumpos
      nlinarith [hseqNormBound n, hsqrt]
    let P : ℝ → ℝ := fun s => ∫ x, v x * uRep s x ∂μ
    have hPcont : ContinuousOn P (Icc 0 T) := by
      simpa [P] using hweakCont.2 v
    have hPseq : Tendsto (fun n => P (seq n)) atTop
        (𝓝 (P t)) := (hPcont t ht).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hseqTend, Filter.Eventually.of_forall hseqIcc⟩)
    have hPseqInner : Tendsto (fun n => inner ℝ v (vSeq n)) atTop
        (𝓝 (‖v‖ ^ 2)) := by
      have hpairSeq (n : ℕ) : P (seq n) = inner ℝ v (vSeq n) := by
        rw [lionsInitialStrongInnerPairing]
        apply integral_congr_ae
        filter_upwards [(hweakCont.1 (seq n) (hseqIcc n)).coeFn_toLp] with x hx
        simp [vSeq, hx]
      have hpairT : P t = ‖v‖ ^ 2 := by
        calc
          P t = inner ℝ v v := by
            rw [lionsInitialStrongInnerPairing]
            apply integral_congr_ae
            filter_upwards [(hweakCont.1 t ht).coeFn_toLp] with x hx
            simp [v, hx]
          _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hEq : (fun n => inner ℝ v (vSeq n)) = fun n => P (seq n) := by
        funext n
        exact (hpairSeq n).symm
      rw [hEq]
      simpa [hpairT] using hPseq
    have hRcont : Continuous fun s : ℝ => ‖v‖ * Real.sqrt (E₀ + D * s) := by
      apply continuous_const.mul
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hRseq : Tendsto (fun n => ‖v‖ * Real.sqrt (E₀ + D * seq n)) atTop
        (𝓝 (‖v‖ * Real.sqrt (E₀ + D * t))) :=
      hRcont.continuousAt.tendsto.comp hseqTend
    have hInnerLe (n : ℕ) :
        inner ℝ v (vSeq n) ≤ ‖v‖ * Real.sqrt (E₀ + D * seq n) := by
      calc
        inner ℝ v (vSeq n) ≤ |inner ℝ v (vSeq n)| := le_abs_self _
        _ ≤ ‖v‖ * ‖vSeq n‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * Real.sqrt (E₀ + D * seq n) :=
          mul_le_mul_of_nonneg_left (hseqNormBoundSqrt n) (norm_nonneg _)
    have hLimitLe : ‖v‖ ^ 2 ≤ ‖v‖ * Real.sqrt (E₀ + D * t) :=
      le_of_tendsto_of_tendsto hPseqInner hRseq (Filter.Eventually.of_forall hInnerLe)
    have hnormBound : ‖v‖ ≤ Real.sqrt (E₀ + D * t) := by
      by_contra hn
      have hlt : Real.sqrt (E₀ + D * t) < ‖v‖ := lt_of_not_ge hn
      have hvpos : 0 < ‖v‖ := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
      have hprod : 0 < ‖v‖ * (‖v‖ - Real.sqrt (E₀ + D * t)) :=
        mul_pos hvpos (sub_pos.mpr hlt)
      nlinarith [hLimitLe]
    have hB := hBnonneg t ht.1
    have hnormSq : ‖v‖ ^ 2 ≤ E₀ + D * t := by
      calc
        ‖v‖ ^ 2 = ‖v‖ * ‖v‖ := by ring
        _ ≤ Real.sqrt (E₀ + D * t) * Real.sqrt (E₀ + D * t) :=
          mul_le_mul hnormBound hnormBound (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = E₀ + D * t := by rw [← sq, Real.sq_sqrt hB]
    rw [hnormV] at hnormSq
    exact hnormSq
  have hPointwiseTarget : ∀ t, t ∈ Icc 0 T →
      (eLpNorm (uRep t) 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤
        (eLpNorm f 2 (GKEK.gibbs U ε)).toReal ^ 2 +
          2 * t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
            ((eLpNorm f ⊤ volume).toReal +
              T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) *
            (GKEK.gibbsTotalMass U ε).toReal := by
    intro t ht
    calc
      (eLpNorm (uRep t) 2 (GKEK.gibbs U ε)).toReal ^ 2 ≤ E₀ + D * t :=
        hPointwise t ht
      _ = (eLpNorm f 2 (GKEK.gibbs U ε)).toReal ^ 2 +
          2 * t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal *
            ((eLpNorm f ⊤ volume).toReal +
              T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) *
            (GKEK.gibbsTotalMass U ε).toReal := by
        dsimp [E₀, D, M, S, Z, μ]
        ring
  let ℓ : Filter ℝ := nhdsWithin 0 (Ioi 0)
  let fLp : Lp ℝ 2 μ := hfMem.toLp f
  let V : ℝ → Lp ℝ 2 μ := fun t =>
    if ht : t ∈ Icc 0 T then (hweakCont.1 t ht).toLp (uRep t) else 0
  let P : ℝ → ℝ := fun t => ∫ x, fLp x * uRep t x ∂μ
  have hIccEventually : ∀ᶠ t in ℓ, t ∈ Icc 0 T := by
    have hupper : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < T := Iio_mem_nhds hT
    have hupperWithin : ∀ᶠ t : ℝ in ℓ, t < T := hupper.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hupperWithin] with t ht0 htT
    exact ⟨le_of_lt ht0, htT.le⟩
  have hidZero : Tendsto id ℓ (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hIdWithin : Tendsto id ℓ (𝓝[Icc 0 T] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hidZero, hIccEventually⟩
  have hzeroIcc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hVzero : V 0 = fLp := by
    dsimp [V, fLp]
    rw [dite_eq_left hzeroIcc]
    exact (hweakCont.1 0 hzeroIcc).toLp_congr hfMem htrace
  have hPcont : ContinuousOn P (Icc 0 T) := by
    simpa [P] using hweakCont.2 fLp
  have hPzero : P 0 = ‖fLp‖ ^ 2 := by
    have hpair (t : ℝ) (ht : t ∈ Icc 0 T) : P t = inner ℝ fLp (V t) := by
      calc
        P t = ∫ x, fLp x * ((hweakCont.1 t ht).toLp (uRep t)) x ∂μ := by
          apply integral_congr_ae
          filter_upwards [(hweakCont.1 t ht).coeFn_toLp] with x hx
          simp [hx]
        _ = inner ℝ fLp ((hweakCont.1 t ht).toLp (uRep t)) :=
          (lionsInitialStrongInnerPairing μ fLp
            ((hweakCont.1 t ht).toLp (uRep t))).symm
        _ = inner ℝ fLp (V t) := by
          dsimp [V]
          rw [dite_eq_left ht]
    calc
      P 0 = inner ℝ fLp (V 0) := hpair 0 hzeroIcc
      _ = inner ℝ fLp fLp := by rw [hVzero]
      _ = ‖fLp‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hPto : Tendsto P ℓ (𝓝 (‖fLp‖ ^ 2)) := by
    have h := (hPcont 0 hzeroIcc).tendsto.comp hIdWithin
    simpa [hPzero] using h
  have hIccNormBound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖V t‖ ^ 2 ≤ E₀ + D * t := by
    have htBound := hPointwise t ht
    have hVeq : V t = (hweakCont.1 t ht).toLp (uRep t) := by
      dsimp [V]
      rw [dite_eq_left ht]
    rw [hVeq, Lp.norm_toLp]
    exact htBound
  have hfnorm : ‖fLp‖ ^ 2 = E₀ := by
    dsimp [fLp, E₀]
    rw [Lp.norm_toLp]
  let E : ℝ → ℝ := fun t => ‖V t - fLp‖ ^ 2
  let R : ℝ → ℝ := fun t => D * t + 2 * (E₀ - P t)
  have hEbound : ∀ᶠ t in ℓ, E t ≤ R t := by
    filter_upwards [hIccEventually] with t ht
    have hpair : P t = inner ℝ fLp (V t) := by
      calc
        P t = ∫ x, fLp x * ((hweakCont.1 t ht).toLp (uRep t)) x ∂μ := by
          apply integral_congr_ae
          filter_upwards [(hweakCont.1 t ht).coeFn_toLp] with x hx
          simp [hx]
        _ = inner ℝ fLp ((hweakCont.1 t ht).toLp (uRep t)) :=
          (lionsInitialStrongInnerPairing μ fLp
            ((hweakCont.1 t ht).toLp (uRep t))).symm
        _ = inner ℝ fLp (V t) := by
          dsimp [V]
          rw [dite_eq_left ht]
    have hinner : inner ℝ (V t) fLp = P t := by
      rw [real_inner_comm]
      exact hpair.symm
    have hsq := norm_sub_sq_real (V t) fLp
    dsimp [E, R]
    rw [hsq]
    nlinarith [hIccNormBound t ht, hfnorm, hinner]
  have hDtendsto : Tendsto (fun t => D * t) ℓ (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hidZero
  have hRestTendsto : Tendsto (fun t => 2 * (E₀ - P t)) ℓ (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => E₀ - P t) ℓ (𝓝 (E₀ - ‖fLp‖ ^ 2)) := by
      exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => E₀) ℓ (𝓝 E₀)).sub hPto
    simpa [hfnorm] using hsub.const_mul 2
  have hRto : Tendsto R ℓ (𝓝 0) := by
    simpa [R] using hDtendsto.add hRestTendsto
  have hEnonneg (t : ℝ) : 0 ≤ E t := sq_nonneg _
  have hEto : Tendsto E ℓ (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards with t
      exact lt_of_lt_of_le ha (hEnonneg t)
    · intro b hb
      filter_upwards [(tendsto_order.1 hRto).2 b hb, hEbound] with t hRt hEt
      exact lt_of_le_of_lt hEt hRt
  have hSqrtE : Tendsto (fun t => Real.sqrt (E t)) ℓ (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hEto)
  have hNormEq : (fun t => Real.sqrt (E t)) =ᶠ[ℓ]
      (fun t => ‖V t - fLp‖) := by
    filter_upwards with t
    simp [E, Real.sqrt_sq (norm_nonneg (V t - fLp))]
  have hNormTo : Tendsto (fun t => ‖V t - fLp‖) ℓ (𝓝 0) :=
    Filter.Tendsto.congr' hNormEq hSqrtE
  have hOfRealTo : Tendsto (fun t => ENNReal.ofReal (‖V t - fLp‖)) ℓ (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hNormTo)
  have hDiffNormEq (t : ℝ) (ht : t ∈ Icc 0 T) :
      eLpNorm (fun x => uRep t x - f x) 2 μ =
        ENNReal.ofReal (‖V t - fLp‖) := by
    let htMem : MemLp (uRep t) 2 μ := hweakCont.1 t ht
    let hdiff : MemLp (fun x => uRep t x - f x) 2 μ := htMem.sub hfMem
    have hsub : hdiff.toLp (fun x => uRep t x - f x) = V t - fLp := by
      have hVeq : V t = htMem.toLp (uRep t) := by
        dsimp [V]
        rw [dite_eq_left ht]
      calc
        hdiff.toLp (fun x => uRep t x - f x) =
            htMem.toLp (uRep t) - hfMem.toLp f := (MemLp.toLp_sub htMem hfMem).symm
        _ = V t - fLp := by rw [hVeq]
    have hnorm : (eLpNorm (fun x => uRep t x - f x) 2 μ).toReal =
        ‖V t - fLp‖ := by
      rw [← Lp.norm_toLp (fun x => uRep t x - f x) hdiff, hsub]
    rw [← ENNReal.ofReal_toReal hdiff.eLpNorm_ne_top, hnorm]
  have hDiffNormEqEventually :
      (fun t => eLpNorm (fun x => uRep t x - f x) 2 μ) =ᶠ[ℓ]
        (fun t => ENNReal.ofReal (‖V t - fLp‖)) := by
    filter_upwards [hIccEventually] with t ht
    exact hDiffNormEq t ht
  have hStrong : Tendsto
      (fun t : ℝ => eLpNorm (fun x => uRep t x - f x) 2 μ) ℓ (𝓝 0) :=
    Filter.Tendsto.congr' hDiffNormEqEventually.symm hOfRealTo
  exact ⟨hPointwiseTarget, hStrong⟩


end GKEK.Internal.Cauchy

end
