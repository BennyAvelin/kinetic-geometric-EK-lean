/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution

/-! # Finite-strip prefix energy for the whole-time Cauchy solution -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Wells

private instance cauchyEnergyStripPrefixGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  dsimp [GKEK.gibbs]
  infer_instance

private theorem cauchyEnergyStripPrefixVolumeAbsolutelyContinuousGibbs
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hLip : LocallyLipschitz U) : volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    have hρcont : Continuous (fun x : GKEK.Phase d =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (hham.neg.div_const ε))
    exact hρcont.measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem cauchyEnergyStripPrefixProductAE {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (F : α × β → ℝ) (v : α → β → ℝ)
    (hF : Measurable F)
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hSlice : ∀ᵐ a ∂μ, F ∘ (fun b => (a, b)) =ᵐ[ν] v a) :
    Function.uncurry (fun a b => F (a, b)) =ᵐ[μ.prod ν] Function.uncurry v := by
  let vM := AEStronglyMeasurable.mk (Function.uncurry v) hv
  have hvM : Measurable vM := hv.measurable_mk
  have hvAE : Function.uncurry v =ᵐ[μ.prod ν] vM := hv.ae_eq_mk
  have hvSection := Measure.ae_ae_eq_curry_of_prod hvAE
  have hsections : ∀ᵐ a ∂μ,
      F ∘ (fun b => (a, b)) =ᵐ[ν] (fun b => vM (a, b)) := by
    filter_upwards [hSlice, hvSection] with a hFa hVa
    change v a =ᵐ[ν] (fun b => vM (a, b)) at hVa
    exact hFa.trans hVa
  have hEqMeas : MeasurableSet {z : α × β | F z = vM z} :=
    measurableSet_eq_fun hF hvM
  have hEq := (Measure.ae_prod_iff_ae_ae hEqMeas).2 hsections
  filter_upwards [hEq, hvAE] with z hFz hvz
  exact hFz.trans hvz.symm

private theorem cauchyEnergyStripPrefixVolumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h

private theorem cauchyEnergyStripPrefixWeakGradientCongr {d : ℕ}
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
    have hcongr : ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

/-- A step in the proof of equation (eq:cauchy-energy): transfer the finite-strip prefix energy
clause of the Cauchy evolution theorem to the supplied solution representative, retaining the common
spacetime gradient witness. -/
theorem cauchy_energy_strip_prefix {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hstrip : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (univ : Set (GKEK.Phase d))) (Function.uncurry u) G ∧
      ∀ t ∈ Icc 0 T,
        (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t,
              (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
          (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
  classical
  have hT : 0 < T := hstrip.data.1
  let hEvolution :=
    (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hU_lip).2.2.1
  obtain ⟨uCanon, huCanon, hUnique, _, hEnergyOut, _, _⟩ :=
    hEvolution T hT hU_nonneg hU_confined f g κ hstrip.data.2 direction
  obtain ⟨G, hGmem, hGweak, hEnergy⟩ := hEnergyOut
  rcases huCanon.graph with ⟨_, huCanonMem, _, _⟩
  rcases hstrip.graph with ⟨_, huMem, _, _⟩
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μG : Measure (ℝ × GKEK.Phase d) := μt.prod (GKEK.gibbs U ε)
  have huCanonMemG : MemLp (Function.uncurry uCanon) 2 μG := by
    exact huCanonMem
  have huMemG : MemLp (Function.uncurry u) 2 μG := by
    exact huMem
  let uCanonRep : ℝ × GKEK.Phase d → ℝ :=
    AEStronglyMeasurable.mk (Function.uncurry uCanon) huCanonMemG.aestronglyMeasurable
  have huCanonRepMeas : Measurable uCanonRep :=
    huCanonMemG.aestronglyMeasurable.measurable_mk
  have huCanonAE : Function.uncurry uCanon =ᵐ[μG] uCanonRep :=
    huCanonMemG.aestronglyMeasurable.ae_eq_mk
  have hCanonSections := Measure.ae_ae_eq_curry_of_prod huCanonAE
  have hSlice : ∀ᵐ s ∂μt,
      (fun x => uCanonRep (s, x)) =ᵐ[GKEK.gibbs U ε] u s := by
    filter_upwards [hCanonSections,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 T))] with s hSec hs
    change uCanon s =ᵐ[GKEK.gibbs U ε] (fun x => uCanonRep (s, x)) at hSec
    have hIcc : s ∈ Icc (0 : ℝ) T := ⟨(mem_Ioo.mp hs).1.le, (mem_Ioo.mp hs).2.le⟩
    exact hSec.symm.trans (hUnique u hstrip s hIcc)
  have hEqRep' :
      Function.uncurry (fun t x => uCanonRep (t, x)) =ᵐ[μG] Function.uncurry u :=
    cauchyEnergyStripPrefixProductAE uCanonRep u huCanonRepMeas
      huMemG.aestronglyMeasurable hSlice
  have hEqRep : uCanonRep =ᵐ[μG] Function.uncurry u := by
    filter_upwards [hEqRep'] with z hz
    change uCanonRep (z.1, z.2) = u z.1 z.2 at hz
    simpa only [Prod.eta, Function.uncurry] using hz
  have hEqGibbs : Function.uncurry uCanon =ᵐ[μG] Function.uncurry u := by
    filter_upwards [huCanonAE, hEqRep] with z hCanon hRep
    change uCanon z.1 z.2 = uCanonRep z at hCanon
    change uCanonRep z = u z.1 z.2 at hRep
    exact hCanon.trans hRep
  have hVolAC : volume ≪ GKEK.gibbs U ε :=
    cauchyEnergyStripPrefixVolumeAbsolutelyContinuousGibbs U ε hU_lip
  let μLeb : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod volume
  have hProdAC : μLeb ≪ μG := by
    exact Measure.AbsolutelyContinuous.rfl.prod hVolAC
  have hEqLebProd : Function.uncurry uCanon =ᵐ[μLeb] Function.uncurry u :=
    hProdAC.ae_eq hEqGibbs
  have hEqStrip : Function.uncurry uCanon =ᵐ[
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))]
        Function.uncurry u := by
    simpa only [μLeb, cauchyEnergyStripPrefixVolumeProdRestrict (d := d) (Ioo 0 T)] using
      hEqLebProd
  have hWeakU := cauchyEnergyStripPrefixWeakGradientCongr
    (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (Function.uncurry u) (Function.uncurry uCanon) G hEqStrip.symm hGweak
  refine ⟨G, hGmem, hWeakU, ?_⟩
  intro t ht
  have hUniqueAt := hUnique u hstrip t ht
  have hEnd :
      (∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x, (uCanon t x) ^ 2 ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards [hUniqueAt] with x hx
    rw [← hx]
  have hAbsIntegrand : ∀ s ∈ Ioo 0 t,
      γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε =
        γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ x * (uCanon s x) ^ 2 ∂GKEK.gibbs U ε := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T :=
      ⟨(mem_Ioo.mp hs).1.le, ((mem_Ioo.mp hs).2.trans_le ht.2).le⟩
    have hκ :
        (∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) =
          ∫ x, κ x * (uCanon s x) ^ 2 ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [hUnique u hstrip s hsIcc] with x hx
      rw [← hx]
    rw [hκ]
  have hAbsPrefix :
      (∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume) =
      ∫ s in Ioo 0 t,
        (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ x * (uCanon s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioo
    exact hAbsIntegrand
  have hSourceIntegrand : ∀ s ∈ Ioo 0 t,
      (∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε) =
        ∫ x, g (s, x) * uCanon s x ∂GKEK.gibbs U ε := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T :=
      ⟨(mem_Ioo.mp hs).1.le, ((mem_Ioo.mp hs).2.trans_le ht.2).le⟩
    apply integral_congr_ae
    filter_upwards [hUnique u hstrip s hsIcc] with x hx
    rw [← hx]
  have hSourcePrefix :
      (∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Ioo 0 t, ∫ x, g (s, x) * uCanon s x ∂GKEK.gibbs U ε ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioo
    exact hSourceIntegrand
  rw [hEnd, hAbsPrefix, hSourcePrefix]
  exact hEnergy t ht

end GKEK.Internal.Wells

end
