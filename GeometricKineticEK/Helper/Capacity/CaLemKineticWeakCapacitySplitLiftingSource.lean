/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparisonOrderedAbsorption
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution

/-!
# Split-source waves for the kinetic weak-capacity lifting
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Capacity

private theorem splitLiftingOperatorMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (_hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : GKEK.IsPhaseTest f) :
    Measurable (fun x => GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∧
      Measurable (fun x => GKEK.adjOp U γ ε (fun z => f z.2) (0, x)) := by
  have hdata := GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData f hf
  rcases hdata with ⟨⟨hQ, _⟩, ⟨hP, _⟩, ⟨hD, _⟩⟩
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgradU : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    (TauCeti.measurable_gradient U).comp hq.measurable
  constructor
  · change Measurable (fun x =>
      inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
        inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => f z.2) (0, x)) +
        γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
    exact ((hp.measurable.inner hQ.measurable).sub
      ((hgradU.add (hp.measurable.const_smul γ)).inner hP.measurable)).add
        (hD.measurable.const_mul (γ * ε))
  · change Measurable (fun x =>
      -inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => f z.2) (0, x)) +
        γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
    exact ((hp.measurable.inner hQ.measurable).neg.add
      ((hgradU.sub (hp.measurable.const_smul γ)).inner hP.measurable)).add
        (hD.measurable.const_mul (γ * ε))

private theorem splitLiftingMeasurableOnUniv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (hf : Measurable f) : GKEK.MeasurableOnDomain Set.univ f := by
  change Measurable (fun x : {x // x ∈ (Set.univ : Set α)} => f x.1)
  exact hf.comp measurable_subtype_coe

private instance splitLiftingGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem splitLiftingVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem splitLiftingContinuousBoundsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (f : GKEK.Phase d → ℝ) (C : ℝ) (hf : Continuous f)
    (hVolGibbs : volume ≪ GKEK.gibbs U ε)
    (hAE : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x ∧ f x ≤ C) :
    ∀ x, 0 ≤ f x ∧ f x ≤ C := by
  have hLowerAE : f =ᵐ[GKEK.gibbs U ε] fun x => max (f x) 0 := by
    filter_upwards [hAE] with x hx
    rw [max_eq_left hx.1]
  have hUpperAE : f =ᵐ[GKEK.gibbs U ε] fun x => min (f x) C := by
    filter_upwards [hAE] with x hx
    rw [min_eq_left hx.2]
  intro x
  have hEqLower : f = fun y => max (f y) 0 :=
    Measure.eq_of_ae_eq (hVolGibbs.ae_eq hLowerAE) hf
      (continuous_max.comp (hf.prodMk continuous_const))
  have hEqUpper : f = fun y => min (f y) C :=
    Measure.eq_of_ae_eq (hVolGibbs.ae_eq hUpperAE) hf
      (continuous_min.comp (hf.prodMk continuous_const))
  have hLower := congrFun hEqLower x
  have hUpper := congrFun hEqUpper x
  constructor
  · rw [hLower]
    exact le_max_right _ _
  · rw [hUpper]
    exact min_le_right _ _

private theorem splitLiftingProductAE {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (F : α × β → ℝ) (v : α → β → ℝ)
    (hF : Measurable F)
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hSlice : ∀ᵐ a ∂μ, F ∘ (fun b => (a, b)) =ᵐ[ν] v a) :
    Function.uncurry (fun a b => F (a, b)) =ᵐ[μ.prod ν]
      Function.uncurry v := by
  let vM := AEStronglyMeasurable.mk (Function.uncurry v) hv
  have hvM : Measurable vM := hv.measurable_mk
  have hvAE : Function.uncurry v =ᵐ[μ.prod ν] vM := hv.ae_eq_mk
  have hvSection := MeasureTheory.Measure.ae_ae_eq_curry_of_prod hvAE
  have hsections : ∀ᵐ a ∂μ,
      F ∘ (fun b => (a, b)) =ᵐ[ν] (fun b => vM (a, b)) := by
    filter_upwards [hSlice, hvSection] with a hFa hVa
    change v a =ᵐ[ν] (fun b => vM (a, b)) at hVa
    exact hFa.trans hVa
  have hEqMeas : MeasurableSet {z : α × β | F z = vM z} :=
    measurableSet_eq_fun hF hvM
  have hEq := (MeasureTheory.Measure.ae_prod_iff_ae_ae hEqMeas).2 hsections
  filter_upwards [hEq, hvAE] with z hFz hvz
  exact hFz.trans hvz.symm

private theorem splitLiftingVolumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ
    (GKEK.Phase d)] using h

private theorem splitLiftingWeakGradientCongr {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] v)
    (hV : GKEK.HasWeakMomentumGradientSpacetimeOn D v G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hV with ⟨hDopen, hGmeas, hVloc, hGloc, hIBP⟩
  refine ⟨hDopen, hGmeas, ?_, hGloc, ?_⟩
  · intro K hK hKD
    have hle : volume.restrict K ≤ volume.restrict D :=
      Measure.restrict_mono_set volume hKD
    have hEqK := (Measure.absolutelyContinuous_of_le hle).ae_eq hEq
    exact (memLp_congr_ae hEqK).mpr (hVloc K hK hKD)
  · intro φ hφ hφD i
    have hcongr :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

private theorem splitLiftingContinuousSlice {d : ℕ}
    (F : ℝ × GKEK.Phase d → ℝ)
    (hF : ContinuousOn F (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (T : ℝ) (hT : 0 < T) : Continuous (fun x => F (T, x)) := by
  have hmap : ContinuousOn (fun x : GKEK.Phase d => (T, x))
      (Set.univ : Set (GKEK.Phase d)) := by fun_prop
  have hmaps : MapsTo (fun x : GKEK.Phase d => (T, x)) Set.univ
      (Set.Ioi 0 ×ˢ Set.univ) := by
    intro x hx
    exact ⟨hT, Set.mem_univ _⟩
  apply continuousOn_univ.mp
  simpa only [Function.comp_def] using hF.comp hmap hmaps

private theorem splitLiftingContinuousOrderAE {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hVolGibbs : volume ≪ GKEK.gibbs U ε)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f ≤ᵐ[GKEK.gibbs U ε] g) : ∀ x, f x ≤ g x := by
  have hfgVol : f ≤ᵐ[volume] g := by
    apply ae_iff.mpr
    apply hVolGibbs
    exact ae_iff.mp hfg
  have hmax : (fun x => max (f x - g x) 0) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hfgVol] with x hx
    rw [max_eq_right (sub_nonpos.mpr hx)]
  have hEq : (fun x => max (f x - g x) 0) = fun _ => (0 : ℝ) :=
    Measure.eq_of_ae_eq hmax
      (continuous_max.comp ((hf.sub hg).prodMk continuous_const)) continuous_const
  intro x
  have hle : f x - g x ≤ max (f x - g x) 0 := le_max_left _ _
  have hxEq := congrFun hEq x
  rw [hxEq] at hle
  linarith

private theorem splitLiftingOrderedWaves {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ₁ κ₂ : GKEK.Phase d → ℝ)
    (u₁ u₂ : ℝ → GKEK.Phase d → ℝ)
    (hfNonneg : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x)
    (hsourceNonneg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z)
    (hκorder : ∀ᵐ x ∂GKEK.gibbs U ε, κ₂ x ≤ κ₁ x)
    (hu₁ : GKEK.Internal.Wells.kineticCauchySolution direction U hLip hU0
      hConf γ hγ ε hε f g κ₁ u₁)
    (hu₂ : GKEK.Internal.Wells.kineticCauchySolution direction U hLip hU0
      hConf γ hγ ε hε f g κ₂ u₂)
    (hcont₁ : ContinuousOn (Function.uncurry u₁)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hcont₂ : ContinuousOn (Function.uncurry u₂)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hVolGibbs : volume ≪ GKEK.gibbs U ε)
    (T : ℝ) (hT : 0 < T) : ∀ x, u₁ T x ≤ u₂ T x := by
  have hcmp := GKEK.Internal.Wells.cauchy_ordered_absorption hd direction
    U hLip hU0 hConf γ ε hγ hε f g κ₁ κ₂ u₁ u₂
    hfNonneg hsourceNonneg hκorder hu₁ hu₂
  rcases hcmp with ⟨_, _, _, horder⟩
  exact splitLiftingContinuousOrderAE U ε hVolGibbs (u₁ T) (u₂ T)
    (splitLiftingContinuousSlice (Function.uncurry u₁) hcont₁ T hT)
    (splitLiftingContinuousSlice (Function.uncurry u₂) hcont₂ T hT)
    (horder T hT.le)

set_option linter.style.haveILetI false in
private theorem splitLiftingFixedTimeLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hMass : GKEK.gibbsTotalMass U ε < ⊤)
    (M : ℝ) (hM : 0 ≤ M)
    (w : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ)
    (hBounds : ∀ k x, 0 ≤ w k x ∧ w k x ≤ M)
    (hMono : ∀ j k, j ≤ k → ∀ x, w k x ≤ w j x)
    (hCont : ∀ k, Continuous (w k)) :
    ∃ W : GKEK.Phase d → ℝ,
      (∀ x, Tendsto (fun k => w k x) atTop (𝓝 (W x))) ∧
      Tendsto (fun k => ∫ x, (w k x - W x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let W : GKEK.Phase d → ℝ := fun x => ⨅ k, w k x
  have hAnti (x : GKEK.Phase d) : Antitone (fun k => w k x) := by
    intro j k hjk
    exact hMono j k hjk x
  have hBdd (x : GKEK.Phase d) : BddBelow (Set.range (fun k => w k x)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨k, rfl⟩
    exact (hBounds k x).1
  have hPoint (x : GKEK.Phase d) :
      Tendsto (fun k => w k x) atTop (𝓝 (W x)) :=
    tendsto_atTop_ciInf (hAnti x) (hBdd x)
  have hWLower (x : GKEK.Phase d) : 0 ≤ W x := by
    apply le_ciInf
    intro k
    exact (hBounds k x).1
  have hWUpper (x : GKEK.Phase d) : W x ≤ M := by
    calc
      W x ≤ w ⟨1, by norm_num⟩ x := ciInf_le (hBdd x) ⟨1, by norm_num⟩
      _ ≤ M := (hBounds ⟨1, by norm_num⟩ x).2
  let rate (n : ℕ) : {r : ℝ // 0 < r} := ⟨(n : ℝ) + 1, by positivity⟩
  have hRateTendsto : Tendsto rate atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro k
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil k.1, ?_⟩
    intro n hn
    apply Subtype.coe_le_coe.mpr
    change k.1 ≤ (n : ℝ) + 1
    calc
      k.1 ≤ (Nat.ceil k.1 : ℝ) := Nat.le_ceil k.1
      _ ≤ (n : ℝ) := by exact_mod_cast hn
      _ ≤ (n : ℝ) + 1 := by linarith
  have hPointNat (x : GKEK.Phase d) :
      Tendsto (fun n : ℕ => w (rate n) x) atTop (𝓝 (W x)) :=
    (hPoint x).comp hRateTendsto
  have hWmeas : Measurable W := by
    apply measurable_of_tendsto_metrizable (f := fun n x => w (rate n) x)
    · intro n
      exact (hCont (rate n)).measurable
    · exact tendsto_pi_nhds.mpr hPointNat
  have hIntegrand (k : {r : ℝ // 0 < r}) :
      AEStronglyMeasurable (fun x => (w k x - W x) ^ 2) μ :=
    (((hCont k).measurable.sub hWmeas).pow_const 2).aestronglyMeasurable
  have hBound (k : {r : ℝ // 0 < r}) : ∀ᵐ x ∂μ,
      ‖(w k x - W x) ^ 2‖ ≤ M ^ 2 := by
    filter_upwards with x
    have hdiff : |w k x - W x| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith [(hBounds k x).1, hWUpper x],
        by linarith [(hBounds k x).2, hWLower x]⟩
    have hprod : 0 ≤ (M - |w k x - W x|) * (M + |w k x - W x|) :=
      mul_nonneg (sub_nonneg.mpr hdiff) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w k x - W x))]
    nlinarith [sq_abs (w k x - W x), hdiff, hprod, hM]
  haveI instSplitLiftingGibbsFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, GKEK.gibbsTotalMass] using hMass
  have hBoundIntegrable : Integrable (fun _ : GKEK.Phase d => M ^ 2) μ := by
    exact integrable_const _
  have hIntegrandLimit (x : GKEK.Phase d) :
      Tendsto (fun n : ℕ => (w (rate n) x - W x) ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ => w (rate n) x - W x) atTop (𝓝 0) := by
      simpa using (hPointNat x).sub_const (W x)
    simpa using hsub.pow 2
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : GKEK.Phase d => M ^ 2)
    (Filter.Eventually.of_forall fun n => hIntegrand (rate n))
    (Filter.Eventually.of_forall fun n => hBound (rate n))
    hBoundIntegrable (Filter.Eventually.of_forall hIntegrandLimit)
  have hDCTNat : Tendsto
      (fun n : ℕ => ∫ x, (w (rate n) x - W x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using hDCT
  have hInt (k : {r : ℝ // 0 < r}) :
      Integrable (fun x => (w k x - W x) ^ 2) μ :=
    hBoundIntegrable.mono' (hIntegrand k) (hBound k)
  have hQmono : Antitone (fun k : {r : ℝ // 0 < r} =>
      ∫ x, (w k x - W x) ^ 2 ∂μ) := by
    intro j k hjk
    apply integral_mono_ae (hInt k) (hInt j)
    filter_upwards with x
    have hWk : W x ≤ w k x := ciInf_le (hBdd x) k
    have hWj : W x ≤ w j x := ciInf_le (hBdd x) j
    have hfirst : 0 ≤ w k x - W x := sub_nonneg.mpr hWk
    have hsecond : 0 ≤ w j x - W x := sub_nonneg.mpr hWj
    have horder : w k x - W x ≤ w j x - W x := sub_le_sub_right (hMono j k hjk x) _
    have hprod : 0 ≤ (w j x - W x - (w k x - W x)) *
        (w j x - W x + (w k x - W x)) :=
      mul_nonneg (sub_nonneg.mpr horder) (by positivity)
    nlinarith [hprod]
  have hQnonneg (k : {r : ℝ // 0 < r}) :
      0 ≤ ∫ x, (w k x - W x) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg (w k x - W x)
  have hDCTAll : Tendsto
      (fun k : {r : ℝ // 0 < r} => ∫ x, (w k x - W x) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards with k
      exact lt_of_lt_of_le ha (hQnonneg k)
    · intro b hb
      have hEventually : ∀ᶠ n : ℕ in atTop,
          (∫ x, (w (rate n) x - W x) ^ 2 ∂μ) < b :=
        hDCTNat.eventually (Iio_mem_nhds hb)
      rcases Filter.eventually_atTop.mp hEventually with ⟨N, hN⟩
      filter_upwards [Filter.eventually_ge_atTop (rate N)] with k hk
      exact lt_of_le_of_lt (hQmono hk) (hN N le_rfl)
  refine ⟨W, hPoint, ?_⟩
  simpa [μ] using hDCTAll

private theorem splitLiftingWave {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (k C : ℝ) (hk : 0 < k)
    (g₀ b : GKEK.Phase d → ℝ)
    (hg₀ : Measurable g₀) (hg₀_bound : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ C)
    (hb : Measurable b) (hb_bound : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    ∃ w : ℝ → GKEK.Phase d → ℝ,
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T
        (fun _ => 0) (fun z => g₀ z.2) (fun x => k * b x) w) ∧
      ContinuousOn (Function.uncurry w)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ T x, 0 < T → 0 ≤ w T x ∧ w T x ≤ T * C) ∧
      GKEK.Internal.Wells.kineticCauchySolution direction U hLip hU0 hConf
        γ hγ ε hε (fun _ => 0) (fun z => g₀ z.2) (fun x => k * b x) w := by
  classical
  have hdpos : 0 < d := by omega
  let g : ℝ × GKEK.Phase d → ℝ := fun z => g₀ z.2
  let κ : GKEK.Phase d → ℝ := fun x => k * b x
  have hg : Measurable g := hg₀.comp measurable_snd
  have hκ : Measurable κ := measurable_const.mul hb
  have hfBound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 0
  have hgBound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    have hCnonneg : 0 ≤ C := le_trans (hg₀_bound 0).1 (hg₀_bound 0).2
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)]
      with z hz
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (hg₀_bound z.2).1]
    exact (hg₀_bound z.2).2
  have hCnonneg : 0 ≤ C := le_trans (hg₀_bound 0).1 (hg₀_bound 0).2
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκ.aestronglyMeasurable.mono_measure Measure.restrict_le_self) k
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have hx := hb_bound x
    rw [abs_of_nonneg (mul_nonneg hk.le hx.1)]
    exact mul_le_of_le_one_right hk.le hx.2
  have hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    exact mul_nonneg hk.le (hb_bound x).1
  have hfMeas : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) :=
    splitLiftingMeasurableOnUniv _ measurable_const
  have hgMeas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change Measurable (fun z : {z // z ∈
      Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g₀ z.1.2)
    exact hg₀.comp (measurable_snd.comp measurable_subtype_coe)
  have hκMeas : GKEK.MeasurableOnDomain Set.univ κ :=
    splitLiftingMeasurableOnUniv κ hκ
  have hglobal := GKEK.Internal.Wells.cauchy_global_evolution hdpos direction
    U hLip hU0 hConf γ ε hγ hε (fun _ => 0) g κ hfMeas hgMeas hκMeas
    hfBound hgBound hκBound hκNonneg
  rcases hglobal with ⟨u, huGlobal, _hglobalUnique⟩
  rcases huGlobal with ⟨_, _, _, _, _, _, _, huEveryT⟩
  let hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hLip
  have hFinite : ∀ n : ℕ, ∃ v : ℝ → GKEK.Phase d → ℝ,
      ∃ vCont : ℝ × GKEK.Phase d → ℝ,
        GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1)
          (fun _ => 0) g κ v ∧
        (∀ v', GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1)
          (fun _ => 0) g κ v' → ∀ t, t ∈ Set.Icc 0 ((n : ℝ) + 1) →
            v t =ᵐ[GKEK.gibbs U ε] v' t) ∧
        ContinuousOn vCont
          (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        ∀ t, 0 < t → t ≤ (n : ℝ) + 1 →
          (fun x => vCont (t, x)) =ᵐ[volume] v t := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) g κ := by
      refine ⟨hfBound, ?_, hκBound, hκNonneg⟩
      unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
      apply hgBound.mono_measure
      apply Measure.restrict_mono_set volume
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht.1, hx⟩
    rcases hEvolution.2.2.1 T hT hU0 hConf (fun _ => 0) g κ hdata
        direction with ⟨v, hv, huniq, _, _, _, hrep⟩
    rcases hrep with ⟨vCont, hvCont, hvContAE, _⟩
    exact ⟨v, vCont, hv, huniq, hvCont, hvContAE⟩
  choose strip stripCont hstrip hstripUniq hstripCont hstripAE using hFinite
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    splitLiftingVolumeAbsolutelyContinuousGibbs U ε hLip
  have hGibbsVol : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hRepAE : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ (n : ℝ) + 1 →
      (fun x => stripCont n (t, x)) =ᵐ[volume] u t := by
    intro n t ht htn
    have huT := huEveryT ((n : ℝ) + 1) (by positivity)
    have hstripU : strip n t =ᵐ[GKEK.gibbs U ε] u t := by
      exact hstripUniq n u huT t ⟨le_of_lt ht, by linarith⟩
    have hstripUvol : strip n t =ᵐ[volume] u t := hVolGibbs.ae_eq hstripU
    have hrepvol := hstripAE n t ht htn
    exact hrepvol.trans hstripUvol
  have hSliceCont (n : ℕ) (t : ℝ) (ht : 0 < t)
      (htn : t ≤ (n : ℝ) + 1) :
      Continuous (fun x => stripCont n (t, x)) := by
    have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x))
        (Set.univ : Set (GKEK.Phase d)) := by fun_prop
    have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
        (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ) := by
      intro x hx
      exact ⟨⟨ht, htn⟩, Set.mem_univ _⟩
    apply continuousOn_univ.mp
    simpa only [Function.comp_def] using (hstripCont n).comp hmap hmaps
  have hRepCompat (n m : ℕ) (t : ℝ) (ht : 0 < t)
      (hnt : t ≤ (n : ℝ) + 1) (hmt : t ≤ (m : ℝ) + 1) :
      ∀ x, stripCont n (t, x) = stripCont m (t, x) := by
    intro x
    have hae : (fun y => stripCont n (t, y)) =ᵐ[volume]
        (fun y => stripCont m (t, y)) :=
      (hRepAE n t ht hnt).trans (hRepAE m t ht hmt).symm
    exact congrFun (Measure.eq_of_ae_eq hae
      (hSliceCont n t ht hnt) (hSliceCont m t ht hmt)) x
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let rep (n : ℕ) : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 = 0 then 0 else (stripDomain n).piecewise (stripCont n) 0 z
  have hrepMeas : ∀ n, Measurable (rep n) := by
    intro n
    have hstripCont' : ContinuousOn (stripCont n) (stripDomain n) := by
      simpa [stripDomain] using hstripCont n
    have hpositive : Measurable ((stripDomain n).piecewise (stripCont n) 0) :=
      hstripCont'.measurable_piecewise continuousOn_const
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have hzset : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage measurable_fst
    exact Measurable.ite hzset (measurable_const) hpositive
  let pickTime : (ℝ × GKEK.Phase d) → ℕ := fun z => Nat.ceil (max z.1 0)
  have hpickMeas : Measurable pickTime :=
    Nat.ceil_mono.measurable.comp (measurable_fst.max measurable_const)
  have hpredMeas (n : ℕ) : MeasurableSet {z : ℝ × GKEK.Phase d |
      n = pickTime z} := by
    convert (measurableSet_singleton n).preimage hpickMeas using 1
    ext z
    simp [eq_comm]
  let cover (z : ℝ × GKEK.Phase d) : ∃ n, n = pickTime z :=
    ⟨pickTime z, rfl⟩
  let globalSpacetime : ℝ × GKEK.Phase d → ℝ :=
    fun z => rep (Nat.find (cover z)) z
  have hglobalMeas : Measurable globalSpacetime := by
    simpa [globalSpacetime] using Measurable.find hrepMeas hpredMeas cover
  let w : ℝ → GKEK.Phase d → ℝ := fun t x => globalSpacetime (t, x)
  have hfindIndex (z : ℝ × GKEK.Phase d) :
      Nat.find (cover z) = pickTime z := Nat.find_spec (cover z)
  have hwZero : w 0 = fun _ => 0 := by
    funext x
    have hi : Nat.find (cover (0, x)) = 0 := by
      calc
        Nat.find (cover (0, x)) = pickTime (0, x) := hfindIndex (0, x)
        _ = 0 := by simp [pickTime]
    change rep (Nat.find (cover (0, x))) (0, x) = 0
    rw [hi]
    simp [rep]
  have hwPositiveRep (t : ℝ) (ht : 0 < t) :
      w t = fun x => stripCont (Nat.ceil t) (t, x) := by
    funext x
    let n : ℕ := Nat.ceil t
    have hmax : max t 0 = t := max_eq_left ht.le
    have hi : Nat.find (cover (t, x)) = n := by
      simpa [cover, pickTime, n, hmax] using hfindIndex (t, x)
    have hnpos : 1 ≤ n := (Nat.one_le_ceil_iff).2 ht
    have htn : t ≤ (n : ℝ) := by
      dsimp [n]
      exact Nat.le_ceil t
    have hdom : (t, x) ∈ stripDomain n := by
      change t ∈ Set.Ioc 0 ((n : ℝ) + 1) ∧ x ∈ Set.univ
      exact ⟨⟨ht, by linarith⟩, Set.mem_univ _⟩
    change rep (Nat.find (cover (t, x))) (t, x) = stripCont n (t, x)
    rw [hi]
    simp [rep, hdom, ht.ne']
  have hwToFixedRep (N : ℕ) (t : ℝ) (ht : 0 < t)
      (htN : t ≤ (N : ℝ) + 1) :
      ∀ x, w t x = stripCont N (t, x) := by
    intro x
    have hrep := hwPositiveRep t ht
    have hceilBound : t ≤ (Nat.ceil t : ℝ) + 1 := by
      have := Nat.le_ceil t
      linarith
    exact hrep ▸ hRepCompat (Nat.ceil t) N t ht hceilBound htN x
  have hwContinuous : ContinuousOn (Function.uncurry w)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro z hz
    have ht : 0 < z.1 := hz.1
    let n : ℕ := Nat.ceil z.1
    have hn : z.1 < (n : ℝ) + 1 := by
      dsimp [n]
      linarith [Nat.le_ceil z.1]
    have hT : 0 < (n : ℝ) + 1 := by positivity
    have hnear : Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ ∈ 𝓝 z := by
      have hz' : z ∈ Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ := by
        exact ⟨⟨ht, hn⟩, Set.mem_univ _⟩
      exact (isOpen_Ioo.prod isOpen_univ).mem_nhds hz'
    have heq : Function.uncurry w =ᶠ[𝓝 z]
        fun z' => stripCont n z' := by
      filter_upwards [hnear] with z' hz'
      have hzpos : 0 < z'.1 := hz'.1.1
      have hzbound : z'.1 ≤ (n : ℝ) + 1 := hz'.1.2.le
      have hfix := hwToFixedRep n z'.1 hzpos hzbound z'.2
      simpa [Function.uncurry, n] using hfix
    have hnbhd : Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ ∈ 𝓝 z :=
      Filter.mem_of_superset hnear (by
        rintro z' ⟨⟨hz₁, hz₂⟩, hz'⟩
        exact ⟨⟨hz₁, hz₂.le⟩, hz'⟩)
    have hcont : ContinuousAt (fun z' => stripCont n z') z :=
      (hstripCont n).continuousAt hnbhd
    exact (hcont.congr heq.symm).continuousWithinAt
  have hwSolution : ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution direction U γ ε T
        (fun _ => 0) g κ w := by
    intro T hT
    have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) g κ := by
      refine ⟨hfBound, ?_, hκBound, hκNonneg⟩
      unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
      apply hgBound.mono_measure
      apply Measure.restrict_mono_set volume
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht.1, hx⟩
    rcases hEvolution.2.2.1 T hT hU0 hConf (fun _ => 0) g κ hdata
        direction with ⟨v, hv, huniq, hpointBound, henergy, hL2, hrep⟩
    rcases hrep with ⟨vCont, hvCont, hvContAE, _⟩
    let Dcc : Set (ℝ × GKEK.Phase d) :=
      Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
    let Dopen : Set (ℝ × GKEK.Phase d) :=
      Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
    have hAEGibbs : ∀ t, t ∈ Set.Icc 0 T →
        w t =ᵐ[GKEK.gibbs U ε] v t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        rw [hwZero]
        simpa using hv.initial.symm
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hN : t ≤ (Nat.ceil t : ℝ) + 1 := by
          linarith [Nat.le_ceil t]
        have hRepGibbs : (fun x => stripCont (Nat.ceil t) (t, x)) =ᵐ[
            GKEK.gibbs U ε] u t :=
          hGibbsVol.ae_eq (hRepAE (Nat.ceil t) t htpos hN)
        have hWGlobal : w t =ᵐ[GKEK.gibbs U ε] u t := by
          rw [hwPositiveRep t htpos]
          exact hRepGibbs
        have hGlobalV : u t =ᵐ[GKEK.gibbs U ε] v t := by
          exact (huniq u (huEveryT T hT) t ht).symm
        exact hWGlobal.trans hGlobalV
    have hAEVolume : ∀ t, t ∈ Set.Icc 0 T →
        w t =ᵐ[volume] v t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        have hzero : w 0 =ᵐ[GKEK.gibbs U ε] v 0 := hAEGibbs 0 ht
        exact hVolGibbs.ae_eq hzero
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hN : t ≤ (Nat.ceil t : ℝ) + 1 := by
          linarith [Nat.le_ceil t]
        have hWGlobal : w t =ᵐ[volume] u t := by
          rw [hwPositiveRep t htpos]
          exact hRepAE (Nat.ceil t) t htpos hN
        have hGlobalV : u t =ᵐ[volume] v t :=
          hVolGibbs.ae_eq (huniq u (huEveryT T hT) t ht).symm
        exact hWGlobal.trans hGlobalV
    have hVsmClosed : AEStronglyMeasurable (Function.uncurry v)
        ((volume.restrict (Set.Icc 0 T)).prod
          (volume : Measure (GKEK.Phase d))) := by
      rw [splitLiftingVolumeProdRestrict (d := d) (Set.Icc 0 T)]
      exact hv.bounded.aestronglyMeasurable
    have hSliceVolClosed : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        (fun x => w t x) =ᵐ[volume] v t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hAEVolume t ht
    have hEqProductClosed := splitLiftingProductAE globalSpacetime
      (fun t x => v t x) hglobalMeas hVsmClosed hSliceVolClosed
    have hEqProductClosed' := hEqProductClosed
    change globalSpacetime =ᵐ[((volume.restrict (Set.Icc 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry v at hEqProductClosed'
    have hEqClosed : globalSpacetime =ᵐ[volume.restrict Dcc]
        Function.uncurry v := by
      rw [← splitLiftingVolumeProdRestrict (d := d) (Set.Icc 0 T)]
      simpa [Dcc] using hEqProductClosed'
    have hBounded : GKEK.EssentiallyBoundedOn volume Dcc
        (Function.uncurry w) := by
      change MemLp globalSpacetime (⊤ : ℝ≥0∞) (volume.restrict Dcc)
      exact (memLp_congr_ae hEqClosed).mpr hv.bounded
    rcases hv.graph with ⟨G, hUmem, hGmem, hGweak⟩
    have hSliceGibbsOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => w t x) =ᵐ[GKEK.gibbs U ε] v t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAEGibbs t ⟨le_of_lt ht.1, ht.2.le⟩
    have hEqProductGibbs := splitLiftingProductAE globalSpacetime
      (fun t x => v t x) hglobalMeas hUmem.aestronglyMeasurable hSliceGibbsOpen
    have hEqProductGibbs' := hEqProductGibbs
    change globalSpacetime =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
      (GKEK.gibbs U ε))] Function.uncurry v at hEqProductGibbs'
    have hSliceVolOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => w t x) =ᵐ[volume] v t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAEVolume t ⟨le_of_lt ht.1, ht.2.le⟩
    have htimeLe : volume.restrict (Set.Ioo 0 T) ≤
        volume.restrict (Set.Icc 0 T) :=
      Measure.restrict_mono_set volume Set.Ioo_subset_Icc_self
    have hVsmOpen : AEStronglyMeasurable (Function.uncurry v)
        ((volume.restrict (Set.Ioo 0 T)).prod
          (volume : Measure (GKEK.Phase d))) :=
      hVsmClosed.mono_measure (Measure.prod_mono htimeLe le_rfl)
    have hEqProductVolOpen := splitLiftingProductAE globalSpacetime
      (fun t x => v t x) hglobalMeas hVsmOpen hSliceVolOpen
    have hEqProductVolOpen' := hEqProductVolOpen
    change globalSpacetime =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry v at hEqProductVolOpen'
    have hEqOpen : globalSpacetime =ᵐ[volume.restrict Dopen]
        Function.uncurry v := by
      rw [← splitLiftingVolumeProdRestrict (d := d) (Set.Ioo 0 T)]
      simpa [Dopen] using hEqProductVolOpen'
    have hGraph : GKEK.KineticCauchyGraphSpace U ε T w := by
      refine ⟨G, ?_, hGmem, ?_⟩
      · change MemLp globalSpacetime (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε))
        exact (memLp_congr_ae hEqProductGibbs').mpr hUmem
      · exact splitLiftingWeakGradientCongr Dopen globalSpacetime
          (Function.uncurry v) G hEqOpen hGweak
    refine ⟨⟨hT, hv.data.2⟩, hBounded,
      (hAEGibbs 0 ⟨le_rfl, hT.le⟩).trans hv.initial, hGraph, ?_, ?_, ?_⟩
    · intro t ht
      exact (memLp_congr_ae (hAEGibbs t ht)).mpr (hv.slice_L2 t ht)
    · intro t₀ ht₀
      apply hv.cont_L2 t₀ ht₀ |>.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply integral_congr_ae
      filter_upwards [hAEGibbs t ht, hAEGibbs t₀ ht₀] with x hxt hx₀
      rw [hxt, hx₀]
    · intro ψ hψ
      have hleft :
          ∫ t in Set.Ioo 0 T, ∫ x,
            w t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
          ∫ t in Set.Ioo 0 T, ∫ x,
            v t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply integral_congr_ae
        filter_upwards [hAEGibbs t ⟨le_of_lt ht.1, ht.2.le⟩] with x hx
        rw [hx]
      rw [hleft]
      exact hv.weak ψ hψ
  have hwGlobal : GKEK.Internal.Wells.kineticCauchySolution direction U
      hLip hU0 hConf γ hγ ε hε (fun _ => 0) g κ w := by
    exact ⟨hfMeas, hκMeas, hgMeas, hfBound, hκBound, hgBound,
      hκNonneg, hwSolution⟩
  have hwBarrier : ∀ T x, 0 < T → 0 ≤ w T x ∧ w T x ≤ T * C := by
    intro T x hT
    have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) g κ := by
      refine ⟨hfBound, ?_, hκBound, hκNonneg⟩
      unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
      apply hgBound.mono_measure
      apply Measure.restrict_mono_set volume
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      exact ⟨ht.1, hy⟩
    rcases hEvolution.2.2.1 T hT hU0 hConf (fun _ => 0) g κ hdata
        direction with ⟨v, hv, huniq, hpointBound, _, _, hrep⟩
    have hnorm : eLpNorm g ⊤ ((volume.restrict (Set.Ioo 0 T)).prod volume) ≤
        ENNReal.ofReal C := by
      have hmeas : AEStronglyMeasurable g
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        have hprodLe : (volume.restrict (Set.Ioo 0 T)).prod volume ≤
            (volume : Measure (ℝ × GKEK.Phase d)) := by
          rw [splitLiftingVolumeProdRestrict (d := d) (Set.Ioo 0 T)]
          exact Measure.restrict_le_self
        exact hg.aestronglyMeasurable.mono_measure hprodLe
      rw [eLpNorm_exponent_top hmeas]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards with z
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (hg₀_bound z.2).1]
      exact (hg₀_bound z.2).2
    have hnormReal : (eLpNorm g ⊤
        ((volume.restrict (Set.Ioo 0 T)).prod volume)).toReal ≤ C := by
      calc
        _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono (by simp) hnorm
        _ = C := ENNReal.toReal_ofReal hCnonneg
    have hAE : ∀ᵐ y ∂GKEK.gibbs U ε,
        0 ≤ w T y ∧ w T y ≤ T * C := by
      have hbound := hpointBound T ⟨le_of_lt hT, le_rfl⟩
      have hvbound : ∀ᵐ y ∂GKEK.gibbs U ε,
          v T y ≤ T * C := by
        filter_upwards [hbound] with y hy
        have habs : |v T y| ≤ T * C := by
          calc
            |v T y| ≤ 0 + T *
                (eLpNorm g ⊤ ((volume.restrict (Set.Ioo 0 T)).prod volume)).toReal := by
                  simpa using hy
            _ ≤ T * C := by
              simpa using mul_le_mul_of_nonneg_left hnormReal hT.le
        exact (abs_le.mp habs).2
      have hcompare := GKEK.Internal.Wells.cauchy_ordered_absorption hd direction
        U hLip hU0 hConf γ ε hγ hε (fun _ => 0) g κ κ w w
        (by filter_upwards with y; simp)
        (by
          filter_upwards [ae_restrict_mem
            (measurableSet_Ioi.prod MeasurableSet.univ)] with z hz
          exact (hg₀_bound z.2).1)
        (by filter_upwards with y; rfl) hwGlobal hwGlobal
      have hnonneg := hcompare.2.2.1 T hT.le
      have hWGlobal : w T =ᵐ[GKEK.gibbs U ε] u T := by
        have hceil : T ≤ (Nat.ceil T : ℝ) + 1 := by
          linarith [Nat.le_ceil T]
        have hRepVol : w T =ᵐ[volume] u T := by
          rw [hwPositiveRep T hT]
          exact hRepAE (Nat.ceil T) T hT hceil
        exact hGibbsVol.ae_eq hRepVol
      have hGlobalV : u T =ᵐ[GKEK.gibbs U ε] v T :=
        (huniq u (huEveryT T hT) T ⟨le_of_lt hT, le_rfl⟩).symm
      have hEq : w T =ᵐ[GKEK.gibbs U ε] v T := hWGlobal.trans hGlobalV
      filter_upwards [hEq, hnonneg, hvbound] with y hEqy hy hUpper
      exact ⟨hy, by rw [hEqy]; exact hUpper⟩
    have hsliceCont : Continuous (fun y => w T y) := by
      rw [hwPositiveRep T hT]
      exact hSliceCont (Nat.ceil T) T hT (by
        have := Nat.le_ceil T
        linarith)
    exact splitLiftingContinuousBoundsAE U ε (w T) (T * C)
      hsliceCont hVolGibbs (by simpa using hAE) x
  exact ⟨w, hwSolution, hwContinuous, hwBarrier, hwGlobal⟩

/-- The split lifting source step in the proof of Lemma (ca:lem:kinetic-weak-capacity). The four
split-source Cauchy waves share one global evolution at each rate; their fixed-time monotone limits
and Gibbs `L²` convergence follow from finite Gibbs mass. -/
theorem kineticWeakCapacitySplitLiftingSource {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (_hAB : Disjoint A.1 B.1)
    (f : GKEK.Phase d → ℝ)
    (hf : GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f)
    (_hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (C CStar : ℝ)
    (hC : ∀ x, |GKEK.generator U γ ε (fun z => f z.2) (0, x)| ≤ C)
    (hCStar : ∀ x, |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ CStar) :
    ∃ wPlus wMinus wPlusStar wMinusStar : ℝ → ℝ → GKEK.Phase d → ℝ,
      (∀ k T, 0 < k → 0 < T →
        IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
          (fun z => max (GKEK.generator U γ ε (fun y => f y.2) (0, z.2)) 0)
          (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
          (fun t => wPlus k t) ∧
        IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
          (fun z => max (-(GKEK.generator U γ ε (fun y => f y.2) (0, z.2))) 0)
          (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
          (fun t => wMinus k t) ∧
        IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
          (fun z => max (GKEK.adjOp U γ ε (fun y => f y.2) (0, z.2)) 0)
          (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
          (fun t => wPlusStar k t) ∧
        IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
          (fun z => max (-(GKEK.adjOp U γ ε (fun y => f y.2) (0, z.2))) 0)
          (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
          (fun t => wMinusStar k t)) ∧
      (∀ k, 0 < k →
        ContinuousOn (Function.uncurry (wPlus k)) (Ioi 0 ×ˢ Set.univ) ∧
        ContinuousOn (Function.uncurry (wMinus k)) (Ioi 0 ×ˢ Set.univ) ∧
        ContinuousOn (Function.uncurry (wPlusStar k)) (Ioi 0 ×ˢ Set.univ) ∧
        ContinuousOn (Function.uncurry (wMinusStar k)) (Ioi 0 ×ˢ Set.univ)) ∧
      (∀ k T x, 0 < k → 0 < T →
        0 ≤ wPlus k T x ∧ wPlus k T x ≤ T * C ∧
        0 ≤ wMinus k T x ∧ wMinus k T x ≤ T * C ∧
        0 ≤ wPlusStar k T x ∧ wPlusStar k T x ≤ T * CStar ∧
        0 ≤ wMinusStar k T x ∧ wMinusStar k T x ≤ T * CStar) ∧
      (∀ j k T x, 0 < j → j ≤ k → 0 < T →
        wPlus k T x ≤ wPlus j T x ∧
        wMinus k T x ≤ wMinus j T x ∧
        wPlusStar k T x ≤ wPlusStar j T x ∧
        wMinusStar k T x ≤ wMinusStar j T x) ∧
      ∀ T, 0 < T →
        ∃ WPlus WMinus WPlusStar WMinusStar : GKEK.Phase d → ℝ,
          (∀ x,
            Tendsto (fun k : {r : ℝ // 0 < r} => wPlus k.1 T x) atTop (𝓝 (WPlus x)) ∧
            Tendsto (fun k : {r : ℝ // 0 < r} => wMinus k.1 T x) atTop (𝓝 (WMinus x)) ∧
            Tendsto (fun k : {r : ℝ // 0 < r} => wPlusStar k.1 T x) atTop
              (𝓝 (WPlusStar x)) ∧
            Tendsto (fun k : {r : ℝ // 0 < r} => wMinusStar k.1 T x) atTop
              (𝓝 (WMinusStar x))) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} =>
            ∫ x, (wPlus k.1 T x - WPlus x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} =>
            ∫ x, (wMinus k.1 T x - WMinus x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} =>
            ∫ x, (wPlusStar k.1 T x - WPlusStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} =>
            ∫ x, (wMinusStar k.1 T x - WMinusStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
  classical
  rcases hUconf with ⟨c, hc, Cconf, hCconf, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, Cconf, hc, hCconf, hconf⟩
  let L : GKEK.Phase d → ℝ := fun x =>
    GKEK.generator U γ ε (fun z => f z.2) (0, x)
  let LStar : GKEK.Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun z => f z.2) (0, x)
  have hOps := splitLiftingOperatorMeasurable U γ ε hUlip f hf.1
  have hLMeas : Measurable L := by simpa [L] using hOps.1
  have hLStarMeas : Measurable LStar := by simpa [LStar] using hOps.2
  have hCNonneg : 0 ≤ C := by
    have h := hC 0
    linarith [abs_nonneg (L 0)]
  have hCStarNonneg : 0 ≤ CStar := by
    have h := hCStar 0
    linarith [abs_nonneg (LStar 0)]
  let gPlus : GKEK.Phase d → ℝ := fun x => max (L x) 0
  let gMinus : GKEK.Phase d → ℝ := fun x => max (-L x) 0
  let gPlusStar : GKEK.Phase d → ℝ := fun x => max (LStar x) 0
  let gMinusStar : GKEK.Phase d → ℝ := fun x => max (-LStar x) 0
  have hGPlusMeas : Measurable gPlus := hLMeas.max measurable_const
  have hGMinusMeas : Measurable gMinus := hLMeas.neg.max measurable_const
  have hGPlusStarMeas : Measurable gPlusStar := hLStarMeas.max measurable_const
  have hGMinusStarMeas : Measurable gMinusStar := hLStarMeas.neg.max measurable_const
  have hGPlusBounds (x : GKEK.Phase d) : 0 ≤ gPlus x ∧ gPlus x ≤ C := by
    rcases abs_le.mp (hC x) with ⟨_, hupper⟩
    exact ⟨le_max_right _ _, max_le hupper hCNonneg⟩
  have hGMinusBounds (x : GKEK.Phase d) : 0 ≤ gMinus x ∧ gMinus x ≤ C := by
    have hneg : abs (-L x) ≤ C := by simpa using hC x
    rcases abs_le.mp hneg with ⟨_, hupper⟩
    exact ⟨le_max_right _ _, max_le hupper hCNonneg⟩
  have hGPlusStarBounds (x : GKEK.Phase d) :
      0 ≤ gPlusStar x ∧ gPlusStar x ≤ CStar := by
    rcases abs_le.mp (hCStar x) with ⟨_, hupper⟩
    exact ⟨le_max_right _ _, max_le hupper hCStarNonneg⟩
  have hGMinusStarBounds (x : GKEK.Phase d) :
      0 ≤ gMinusStar x ∧ gMinusStar x ≤ CStar := by
    have hneg : abs (-LStar x) ≤ CStar := by simpa using hCStar x
    rcases abs_le.mp hneg with ⟨_, hupper⟩
    exact ⟨le_max_right _ _, max_le hupper hCStarNonneg⟩
  let E : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let b : GKEK.Phase d → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hEopen : IsOpen E := isOpen_interior.union isOpen_interior
  have hEmeas : MeasurableSet E := hEopen.measurableSet
  have hbMeas : Measurable b := measurable_const.indicator hEmeas
  have hbBounds (x : GKEK.Phase d) : 0 ≤ b x ∧ b x ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [b, hx]
  have hPlusExists : ∀ k : {r : ℝ // 0 < r}, ∃ w,
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
        (fun _ => 0) (fun z => gPlus z.2) (fun x => k.1 * b x) w) ∧
      ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ T x, 0 < T → 0 ≤ w T x ∧ w T x ≤ T * C) ∧
      GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0 hConf
        γ hγ ε hε (fun _ => 0) (fun z => gPlus z.2) (fun x => k.1 * b x) w := by
    intro k
    rcases splitLiftingWave hd U hUlip hU0 hConf γ ε hγ hε .forward k.1 C k.2
      gPlus b hGPlusMeas hGPlusBounds hbMeas hbBounds with
      ⟨w, hsol, hcont, hbarrier, hglobal⟩
    exact ⟨w, hsol, hcont, hbarrier, hglobal⟩
  choose wPlusSub hPlusSolutionSub hPlusContinuousSub hPlusBarrierSub hPlusGlobalSub
    using hPlusExists
  have hMinusExists : ∀ k : {r : ℝ // 0 < r}, ∃ w,
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
        (fun _ => 0) (fun z => gMinus z.2) (fun x => k.1 * b x) w) ∧
      ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ T x, 0 < T → 0 ≤ w T x ∧ w T x ≤ T * C) ∧
      GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0 hConf
        γ hγ ε hε (fun _ => 0) (fun z => gMinus z.2) (fun x => k.1 * b x) w := by
    intro k
    rcases splitLiftingWave hd U hUlip hU0 hConf γ ε hγ hε .forward k.1 C k.2
      gMinus b hGMinusMeas hGMinusBounds hbMeas hbBounds with
      ⟨w, hsol, hcont, hbarrier, hglobal⟩
    exact ⟨w, hsol, hcont, hbarrier, hglobal⟩
  choose wMinusSub hMinusSolutionSub hMinusContinuousSub hMinusBarrierSub hMinusGlobalSub
    using hMinusExists
  have hPlusStarExists : ∀ k : {r : ℝ // 0 < r}, ∃ w,
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution .adjoint U γ ε T
        (fun _ => 0) (fun z => gPlusStar z.2) (fun x => k.1 * b x) w) ∧
      ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ T x, 0 < T → 0 ≤ w T x ∧ w T x ≤ T * CStar) ∧
      GKEK.Internal.Wells.kineticCauchySolution .adjoint U hUlip hU0 hConf
        γ hγ ε hε (fun _ => 0) (fun z => gPlusStar z.2) (fun x => k.1 * b x) w := by
    intro k
    rcases splitLiftingWave hd U hUlip hU0 hConf γ ε hγ hε .adjoint k.1 CStar k.2
      gPlusStar b hGPlusStarMeas hGPlusStarBounds hbMeas hbBounds with
      ⟨w, hsol, hcont, hbarrier, hglobal⟩
    exact ⟨w, hsol, hcont, hbarrier, hglobal⟩
  choose wPlusStarSub hPlusStarSolutionSub hPlusStarContinuousSub hPlusStarBarrierSub
    hPlusStarGlobalSub using hPlusStarExists
  have hMinusStarExists : ∀ k : {r : ℝ // 0 < r}, ∃ w,
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution .adjoint U γ ε T
        (fun _ => 0) (fun z => gMinusStar z.2) (fun x => k.1 * b x) w) ∧
      ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ T x, 0 < T → 0 ≤ w T x ∧ w T x ≤ T * CStar) ∧
      GKEK.Internal.Wells.kineticCauchySolution .adjoint U hUlip hU0 hConf
        γ hγ ε hε (fun _ => 0) (fun z => gMinusStar z.2) (fun x => k.1 * b x) w := by
    intro k
    rcases splitLiftingWave hd U hUlip hU0 hConf γ ε hγ hε .adjoint k.1 CStar k.2
      gMinusStar b hGMinusStarMeas hGMinusStarBounds hbMeas hbBounds with
      ⟨w, hsol, hcont, hbarrier, hglobal⟩
    exact ⟨w, hsol, hcont, hbarrier, hglobal⟩
  choose wMinusStarSub hMinusStarSolutionSub hMinusStarContinuousSub
    hMinusStarBarrierSub hMinusStarGlobalSub using hMinusStarExists
  let wPlus : ℝ → ℝ → GKEK.Phase d → ℝ := fun k =>
    if hk : 0 < k then wPlusSub ⟨k, hk⟩ else fun _ _ => 0
  let wMinus : ℝ → ℝ → GKEK.Phase d → ℝ := fun k =>
    if hk : 0 < k then wMinusSub ⟨k, hk⟩ else fun _ _ => 0
  let wPlusStar : ℝ → ℝ → GKEK.Phase d → ℝ := fun k =>
    if hk : 0 < k then wPlusStarSub ⟨k, hk⟩ else fun _ _ => 0
  let wMinusStar : ℝ → ℝ → GKEK.Phase d → ℝ := fun k =>
    if hk : 0 < k then wMinusStarSub ⟨k, hk⟩ else fun _ _ => 0
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    splitLiftingVolumeAbsolutelyContinuousGibbs U ε hUlip
  have hMass : GKEK.gibbsTotalMass U ε < ⊤ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hUlip hU0 hConf).1
  have hSolutions : ∀ k T, 0 < k → 0 < T →
      IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
        (fun z => max (GKEK.generator U γ ε (fun y => f y.2) (0, z.2)) 0)
        (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wPlus k t) ∧
      IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
        (fun z => max (-(GKEK.generator U γ ε (fun y => f y.2) (0, z.2))) 0)
        (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wMinus k t) ∧
      IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
        (fun z => max (GKEK.adjOp U γ ε (fun y => f y.2) (0, z.2)) 0)
        (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wPlusStar k t) ∧
      IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
        (fun z => max (-(GKEK.adjOp U γ ε (fun y => f y.2) (0, z.2))) 0)
        (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wMinusStar k t) := by
    intro k T hk hT
    let kr : {r : ℝ // 0 < r} := ⟨k, hk⟩
    have hp := hPlusSolutionSub kr T hT
    have hm := hMinusSolutionSub kr T hT
    have hps := hPlusStarSolutionSub kr T hT
    have hms := hMinusStarSolutionSub kr T hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [wPlus, hk, kr, gPlus, L, b, E] using hp
    · simpa [wMinus, hk, kr, gMinus, L, b, E] using hm
    · simpa [wPlusStar, hk, kr, gPlusStar, LStar, b, E] using hps
    · simpa [wMinusStar, hk, kr, gMinusStar, LStar, b, E] using hms
  have hContinuous : ∀ k, 0 < k →
      ContinuousOn (Function.uncurry (wPlus k)) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (wMinus k)) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (wPlusStar k)) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (wMinusStar k)) (Ioi 0 ×ˢ Set.univ) := by
    intro k hk
    let kr : {r : ℝ // 0 < r} := ⟨k, hk⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [wPlus, hk, kr] using hPlusContinuousSub kr
    · simpa [wMinus, hk, kr] using hMinusContinuousSub kr
    · simpa [wPlusStar, hk, kr] using hPlusStarContinuousSub kr
    · simpa [wMinusStar, hk, kr] using hMinusStarContinuousSub kr
  have hBarrier : ∀ k T x, 0 < k → 0 < T →
      0 ≤ wPlus k T x ∧ wPlus k T x ≤ T * C ∧
      0 ≤ wMinus k T x ∧ wMinus k T x ≤ T * C ∧
      0 ≤ wPlusStar k T x ∧ wPlusStar k T x ≤ T * CStar ∧
      0 ≤ wMinusStar k T x ∧ wMinusStar k T x ≤ T * CStar := by
    intro k T x hk hT
    let kr : {r : ℝ // 0 < r} := ⟨k, hk⟩
    rcases hPlusBarrierSub kr T x hT with ⟨hp0, hpC⟩
    rcases hMinusBarrierSub kr T x hT with ⟨hm0, hmC⟩
    rcases hPlusStarBarrierSub kr T x hT with ⟨hps0, hpsC⟩
    rcases hMinusStarBarrierSub kr T x hT with ⟨hms0, hmsC⟩
    have hsub :
        0 ≤ wPlusSub kr T x ∧ wPlusSub kr T x ≤ T * C ∧
        0 ≤ wMinusSub kr T x ∧ wMinusSub kr T x ≤ T * C ∧
        0 ≤ wPlusStarSub kr T x ∧ wPlusStarSub kr T x ≤ T * CStar ∧
        0 ≤ wMinusStarSub kr T x ∧ wMinusStarSub kr T x ≤ T * CStar :=
      ⟨hp0, hpC, hm0, hmC, hps0, hpsC, hms0, hmsC⟩
    simpa only [wPlus, wMinus, wPlusStar, wMinusStar, dite_eq_left hk] using hsub
  have hSourcePlus : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ gPlus z.2 := by
    filter_upwards with z
    exact (hGPlusBounds z.2).1
  have hSourceMinus : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ gMinus z.2 := by
    filter_upwards with z
    exact (hGMinusBounds z.2).1
  have hSourcePlusStar : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ gPlusStar z.2 := by
    filter_upwards with z
    exact (hGPlusStarBounds z.2).1
  have hSourceMinusStar : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ gMinusStar z.2 := by
    filter_upwards with z
    exact (hGMinusStarBounds z.2).1
  have hMonoPlusSub : ∀ j k : {r : ℝ // 0 < r}, j ≤ k → ∀ T, 0 < T → ∀ x,
      wPlusSub k T x ≤ wPlusSub j T x := by
    intro j k hjk T hT x
    have hκorder : ∀ᵐ y ∂GKEK.gibbs U ε, j.1 * b y ≤ k.1 * b y := by
      filter_upwards with y
      exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.mp hjk) (hbBounds y).1
    exact splitLiftingOrderedWaves hd .forward U hUlip hU0 hConf γ ε hγ hε
      (fun _ => 0) (fun z => gPlus z.2) (fun y => k.1 * b y) (fun y => j.1 * b y)
      (wPlusSub k) (wPlusSub j) (by filter_upwards with y; simp) hSourcePlus hκorder
      (hPlusGlobalSub k) (hPlusGlobalSub j) (hPlusContinuousSub k)
      (hPlusContinuousSub j) hVolGibbs T hT x
  have hMonoMinusSub : ∀ j k : {r : ℝ // 0 < r}, j ≤ k → ∀ T, 0 < T → ∀ x,
      wMinusSub k T x ≤ wMinusSub j T x := by
    intro j k hjk T hT x
    have hκorder : ∀ᵐ y ∂GKEK.gibbs U ε, j.1 * b y ≤ k.1 * b y := by
      filter_upwards with y
      exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.mp hjk) (hbBounds y).1
    exact splitLiftingOrderedWaves hd .forward U hUlip hU0 hConf γ ε hγ hε
      (fun _ => 0) (fun z => gMinus z.2) (fun y => k.1 * b y) (fun y => j.1 * b y)
      (wMinusSub k) (wMinusSub j) (by filter_upwards with y; simp) hSourceMinus hκorder
      (hMinusGlobalSub k) (hMinusGlobalSub j) (hMinusContinuousSub k)
      (hMinusContinuousSub j) hVolGibbs T hT x
  have hMonoPlusStarSub : ∀ j k : {r : ℝ // 0 < r}, j ≤ k → ∀ T, 0 < T → ∀ x,
      wPlusStarSub k T x ≤ wPlusStarSub j T x := by
    intro j k hjk T hT x
    have hκorder : ∀ᵐ y ∂GKEK.gibbs U ε, j.1 * b y ≤ k.1 * b y := by
      filter_upwards with y
      exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.mp hjk) (hbBounds y).1
    exact splitLiftingOrderedWaves hd .adjoint U hUlip hU0 hConf γ ε hγ hε
      (fun _ => 0) (fun z => gPlusStar z.2) (fun y => k.1 * b y) (fun y => j.1 * b y)
      (wPlusStarSub k) (wPlusStarSub j) (by filter_upwards with y; simp)
      hSourcePlusStar hκorder (hPlusStarGlobalSub k) (hPlusStarGlobalSub j)
      (hPlusStarContinuousSub k) (hPlusStarContinuousSub j) hVolGibbs T hT x
  have hMonoMinusStarSub : ∀ j k : {r : ℝ // 0 < r}, j ≤ k → ∀ T, 0 < T → ∀ x,
      wMinusStarSub k T x ≤ wMinusStarSub j T x := by
    intro j k hjk T hT x
    have hκorder : ∀ᵐ y ∂GKEK.gibbs U ε, j.1 * b y ≤ k.1 * b y := by
      filter_upwards with y
      exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.mp hjk) (hbBounds y).1
    exact splitLiftingOrderedWaves hd .adjoint U hUlip hU0 hConf γ ε hγ hε
      (fun _ => 0) (fun z => gMinusStar z.2) (fun y => k.1 * b y) (fun y => j.1 * b y)
      (wMinusStarSub k) (wMinusStarSub j) (by filter_upwards with y; simp)
      hSourceMinusStar hκorder (hMinusStarGlobalSub k) (hMinusStarGlobalSub j)
      (hMinusStarContinuousSub k) (hMinusStarContinuousSub j) hVolGibbs T hT x
  have hMonotone : ∀ j k T x, 0 < j → j ≤ k → 0 < T →
      wPlus k T x ≤ wPlus j T x ∧
      wMinus k T x ≤ wMinus j T x ∧
      wPlusStar k T x ≤ wPlusStar j T x ∧
      wMinusStar k T x ≤ wMinusStar j T x := by
    intro j k T x hj hjk hT
    have hk : 0 < k := lt_of_lt_of_le hj hjk
    let js : {r : ℝ // 0 < r} := ⟨j, hj⟩
    let ks : {r : ℝ // 0 < r} := ⟨k, hk⟩
    have hjks : js ≤ ks := Subtype.coe_le_coe.mpr hjk
    rcases hMonoPlusSub js ks hjks T hT x with hp
    rcases hMonoMinusSub js ks hjks T hT x with hm
    rcases hMonoPlusStarSub js ks hjks T hT x with hps
    rcases hMonoMinusStarSub js ks hjks T hT x with hms
    simpa [wPlus, wMinus, wPlusStar, wMinusStar, hj, hk, js, ks] using
      (show wPlusSub ks T x ≤ wPlusSub js T x ∧
        wMinusSub ks T x ≤ wMinusSub js T x ∧
        wPlusStarSub ks T x ≤ wPlusStarSub js T x ∧
        wMinusStarSub ks T x ≤ wMinusStarSub js T x from ⟨hp, hm, hps, hms⟩)
  have hFixedLimits : ∀ T, 0 < T →
      ∃ WPlus WMinus WPlusStar WMinusStar : GKEK.Phase d → ℝ,
        (∀ x,
          Tendsto (fun k : {r : ℝ // 0 < r} => wPlus k.1 T x) atTop (𝓝 (WPlus x)) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} => wMinus k.1 T x) atTop (𝓝 (WMinus x)) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} => wPlusStar k.1 T x) atTop
            (𝓝 (WPlusStar x)) ∧
          Tendsto (fun k : {r : ℝ // 0 < r} => wMinusStar k.1 T x) atTop
            (𝓝 (WMinusStar x))) ∧
        Tendsto (fun k : {r : ℝ // 0 < r} =>
          ∫ x, (wPlus k.1 T x - WPlus x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
        Tendsto (fun k : {r : ℝ // 0 < r} =>
          ∫ x, (wMinus k.1 T x - WMinus x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
        Tendsto (fun k : {r : ℝ // 0 < r} =>
          ∫ x, (wPlusStar k.1 T x - WPlusStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
        Tendsto (fun k : {r : ℝ // 0 < r} =>
          ∫ x, (wMinusStar k.1 T x - WMinusStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    intro T hT
    have hPlusLimit := splitLiftingFixedTimeLimit U ε hMass (T * C)
      (mul_nonneg hT.le hCNonneg) (fun k x => wPlusSub k T x)
      (fun k x => hPlusBarrierSub k T x hT)
      (fun j k hjk x => hMonoPlusSub j k hjk T hT x)
      (fun k => splitLiftingContinuousSlice (Function.uncurry (wPlusSub k))
        (hPlusContinuousSub k) T hT)
    have hMinusLimit := splitLiftingFixedTimeLimit U ε hMass (T * C)
      (mul_nonneg hT.le hCNonneg) (fun k x => wMinusSub k T x)
      (fun k x => hMinusBarrierSub k T x hT)
      (fun j k hjk x => hMonoMinusSub j k hjk T hT x)
      (fun k => splitLiftingContinuousSlice (Function.uncurry (wMinusSub k))
        (hMinusContinuousSub k) T hT)
    have hPlusStarLimit := splitLiftingFixedTimeLimit U ε hMass (T * CStar)
      (mul_nonneg hT.le hCStarNonneg) (fun k x => wPlusStarSub k T x)
      (fun k x => hPlusStarBarrierSub k T x hT)
      (fun j k hjk x => hMonoPlusStarSub j k hjk T hT x)
      (fun k => splitLiftingContinuousSlice (Function.uncurry (wPlusStarSub k))
        (hPlusStarContinuousSub k) T hT)
    have hMinusStarLimit := splitLiftingFixedTimeLimit U ε hMass (T * CStar)
      (mul_nonneg hT.le hCStarNonneg) (fun k x => wMinusStarSub k T x)
      (fun k x => hMinusStarBarrierSub k T x hT)
      (fun j k hjk x => hMonoMinusStarSub j k hjk T hT x)
      (fun k => splitLiftingContinuousSlice (Function.uncurry (wMinusStarSub k))
        (hMinusStarContinuousSub k) T hT)
    rcases hPlusLimit with ⟨WP, hPpoint, hPl2⟩
    rcases hMinusLimit with ⟨WM, hMpoint, hMl2⟩
    rcases hPlusStarLimit with ⟨WPS, hPSpoint, hPSl2⟩
    rcases hMinusStarLimit with ⟨WMS, hMSpoint, hMSl2⟩
    refine ⟨WP, WM, WPS, WMS, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [wPlus, fun k : {r : ℝ // 0 < r} => k.2] using hPpoint x
      · simpa [wMinus, fun k : {r : ℝ // 0 < r} => k.2] using hMpoint x
      · simpa [wPlusStar, fun k : {r : ℝ // 0 < r} => k.2] using hPSpoint x
      · simpa [wMinusStar, fun k : {r : ℝ // 0 < r} => k.2] using hMSpoint x
    · simpa [wPlus, fun k : {r : ℝ // 0 < r} => k.2] using hPl2
    · simpa [wMinus, fun k : {r : ℝ // 0 < r} => k.2] using hMl2
    · simpa [wPlusStar, fun k : {r : ℝ // 0 < r} => k.2] using hPSl2
    · simpa [wMinusStar, fun k : {r : ℝ // 0 < r} => k.2] using hMSl2
  exact ⟨wPlus, wMinus, wPlusStar, wMinusStar, hSolutions, hContinuous,
    hBarrier, hMonotone, hFixedLimits⟩

end GKEK.Internal.Capacity

end
