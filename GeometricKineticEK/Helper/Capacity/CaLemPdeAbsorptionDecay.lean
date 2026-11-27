/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecayDecreasingTimeLimit
public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecayZeroDissipationLimit
public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecayVanishingConstant
public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecayLocalUniformDecay
public import GeometricKineticEK.Helper.Capacity.CaReflectionDomainClosure
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparisonOrderedAbsorption

/-! # Decay and penalty order for homogeneous absorption -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private def pdeAbsorptionReflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d)) (LinearIsometryEquiv.neg ℝ)

private def pdeAbsorptionReflectionHomeomorph (d : ℕ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d :=
  (pdeAbsorptionReflectionLinIso d).toHomeomorph

private theorem pdeAbsorptionReflectionHomeomorph_apply {d : ℕ}
    (x : GKEK.Phase d) :
    pdeAbsorptionReflectionHomeomorph d x = GKEK.momentumReflection x := by
  unfold pdeAbsorptionReflectionHomeomorph
  change pdeAbsorptionReflectionLinIso d x = _
  unfold pdeAbsorptionReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem pdeAbsorptionReflection_involutive {d : ℕ}
    (x : GKEK.Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, neg_neg]

private theorem pdeAbsorptionGlobalEvolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε r : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hr : 0 < r)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (u : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => r * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) u) :
    GKEK.Internal.Wells.kineticCauchySolution direction U hUlip hUnonneg
      (by
        rcases hUconf with ⟨c, hc, C, hC, hconf⟩
        exact ⟨c, C, hc, hC, hconf⟩)
      γ hγ ε hε (fun _ => 1) (fun _ => 0)
      (fun x => r * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) u := by
  classical
  let K : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let κ : GKEK.Phase d → ℝ := fun x => r * K.indicator (fun _ => (1 : ℝ)) x
  have hKopen : IsOpen K := isOpen_interior.union isOpen_interior
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hKopen.measurableSet)
  have hκdomain : GKEK.MeasurableOnDomain Set.univ κ := by
    change Measurable (fun x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))} => κ x)
    exact hκmeas.comp measurable_subtype_coe
  have hκbound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) r
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ K
    · simp [κ, hx, abs_of_pos hr]
    · simp [κ, hx, hr.le]
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [κ, hx, hr.le]
  have hfmeas : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    change Measurable (fun x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))} => (1 : ℝ))
    exact measurable_const
  have hgmeas : GKEK.MeasurableOnDomain
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun z : {z : ℝ × GKEK.Phase d //
      z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => (0 : ℝ))
    exact measurable_const
  have hfbound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 1
  have hgbound : GKEK.EssentiallyBoundedOn volume
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 0
  have hκdomain' : GKEK.MeasurableOnDomain Set.univ
      (fun x => r * K.indicator (fun _ => (1 : ℝ)) x) := by
    simpa [κ] using hκdomain
  have hκbound' : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun x => r * K.indicator (fun _ => (1 : ℝ)) x) := by
    simpa [κ] using hκbound
  have hκnonneg' : ∀ᵐ x ∂volume,
      0 ≤ r * K.indicator (fun _ => (1 : ℝ)) x := by
    simpa [κ] using hκnonneg
  unfold GKEK.Internal.Wells.kineticCauchySolution
  refine ⟨hfmeas, hκdomain', hgmeas, hfbound, hκbound', hgbound,
    hκnonneg', ?_⟩
  intro T hT
  simpa [K] using hstrip T hT

private theorem pdeAbsorptionContinuousSlice {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    {t : ℝ} (ht : 0 < t) : Continuous (v t) := by
  have hmap : Continuous (fun x : GKEK.Phase d => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hmap_domain : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨ht, Set.mem_univ x⟩
  have hcont' := hcont.comp hmap.continuousOn hmap_domain
  have hcont'' : ContinuousOn (fun x : GKEK.Phase d => v t x) Set.univ := by
    have hEq : (fun x : GKEK.Phase d => v t x) =
        Function.uncurry v ∘ (fun x => (t, x)) := by
      funext x
      rfl
    rw [hEq]
    exact hcont'
  exact continuousOn_univ.mp hcont''

private theorem pdeAbsorptionGibbsFullSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hUlip.continuous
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

private theorem pdeAbsorptionAEOrderPointwise {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f ≤ᵐ[GKEK.gibbs U ε] g) : ∀ x, f x ≤ g x := by
  have hVolGibbs := pdeAbsorptionGibbsFullSupport U ε hUlip
  intro x
  by_contra hnot
  have hx : g x < f x := lt_of_not_ge hnot
  let S : Set (GKEK.Phase d) := {y | g y < f y}
  have hSopen : IsOpen S := by
    dsimp [S]
    exact isOpen_lt hg hf
  have hSpositive : 0 < volume S := hSopen.measure_pos volume ⟨x, hx⟩
  have hSnull : GKEK.gibbs U ε S = 0 := by
    have hAE := ae_iff.mp hfg
    simpa [S, not_le] using hAE
  have hVnull : volume S = 0 := by
    apply hVolGibbs
    exact hSnull
  exact (ne_of_gt hSpositive) hVnull

private theorem pdeAbsorptionOrderedRates {d : ℕ}
    (hd : 1 ≤ d) (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (u : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ r, ∀ T, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x)
      (u r))
    (hcont : ∀ r, ContinuousOn (Function.uncurry (u r))
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∀ j k : {r : ℝ // 0 < r}, j.1 ≤ k.1 → ∀ t, 0 < t → ∀ x,
      u k t x ≤ u j t x := by
  classical
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, C, hc, hC, hconf⟩
  let K : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let κ : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ :=
    fun r x => r.1 * K.indicator (fun _ => (1 : ℝ)) x
  have hdata (r : {r : ℝ // 0 < r}) :
      GKEK.Internal.Wells.kineticCauchySolution direction U hUlip hUnonneg
        hConf γ hγ ε hε (fun _ => 1) (fun _ => 0) (κ r) (u r) := by
    have h := pdeAbsorptionGlobalEvolution direction U hUlip hUnonneg
      ⟨c, hc, C, hC, hconf⟩ γ ε r.1 hγ hε r.2 A B (u r) (hstrip r)
    simpa [κ, K] using h
  have hfNonneg : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun _ => by norm_num
  have hgNonneg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))),
      0 ≤ (0 : ℝ) := Filter.Eventually.of_forall fun _ => le_rfl
  intro j k hjk t ht x
  have hκorder : ∀ x, κ j x ≤ κ k x := by
    intro x
    by_cases hx : x ∈ K
    · simpa only [κ, Set.indicator_of_mem hx, mul_one] using hjk
    · simp only [κ, Set.indicator_of_notMem hx, mul_zero]
      exact le_rfl
  have hordered := GKEK.Internal.Wells.cauchy_ordered_absorption
    hd direction U hUlip hUnonneg
    hConf γ ε hγ hε (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    (κ k) (κ j) (u k) (u j) hfNonneg hgNonneg
    (Filter.Eventually.of_forall hκorder) (hdata k) (hdata j)
  have hAE := hordered.2.2.2 t ht.le
  exact pdeAbsorptionAEOrderPointwise U ε hUlip (u k t) (u j t)
    (pdeAbsorptionContinuousSlice (u k) (hcont k) ht)
    (pdeAbsorptionContinuousSlice (u j) (hcont j) ht) hAE x

private theorem pdeAbsorptionReflectedContinuous {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ContinuousOn (Function.uncurry (fun t x => v t (GKEK.momentumReflection x)))
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have hR : Continuous (GKEK.momentumReflection : GKEK.Phase d → GKEK.Phase d) :=
    (pdeAbsorptionReflectionHomeomorph d).continuous.congr
      (fun x => pdeAbsorptionReflectionHomeomorph_apply x)
  have hmap : Continuous (fun z : ℝ × GKEK.Phase d =>
      (z.1, GKEK.momentumReflection z.2)) :=
    continuous_fst.prodMk (hR.comp continuous_snd)
  have hmap_domain : MapsTo (fun z : ℝ × GKEK.Phase d =>
      (z.1, GKEK.momentumReflection z.2))
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro z hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hcomp := hcont.comp hmap.continuousOn hmap_domain
  have hEq : Function.uncurry (fun t x => v t (GKEK.momentumReflection x)) =
      Function.uncurry v ∘ (fun z : ℝ × GKEK.Phase d =>
        (z.1, GKEK.momentumReflection z.2)) := by
    funext z
    rfl
  rw [hEq]
  exact hcomp


/-- Lemma (ca:lem:pde-absorption-decay): the homogeneous forward and adjoint absorption evolutions
decay in Gibbs `L²` and locally uniformly, and increasing the absorption rate decreases both
solutions. -/
theorem pdeAbsorptionDecay {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) :
    ∃ varpi varpiStar : ℝ → ℝ → GKEK.Phase d → ℝ,
      (∀ j, 0 < j → ∀ T, 0 < T →
        IsKineticCauchySolution .forward U γ ε T (fun _ => 1) (fun _ => 0)
          (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x)
          (varpi j) ∧
        IsKineticCauchySolution .adjoint U γ ε T (fun _ => 1) (fun _ => 0)
          (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x)
          (varpiStar j)) ∧
      (∀ j, 0 < j →
        ContinuousOn (Function.uncurry (varpi j))
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        ContinuousOn (Function.uncurry (varpiStar j))
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) ∧
      (∀ j, 0 < j → ∀ t s, 0 < t → 0 < s → ∀ x,
        0 ≤ varpi j (t + s) x ∧ varpi j (t + s) x ≤ varpi j t x ∧ varpi j t x ≤ 1 ∧
        0 ≤ varpiStar j (t + s) x ∧ varpiStar j (t + s) x ≤ varpiStar j t x ∧
        varpiStar j t x ≤ 1) ∧
      (∀ j, 0 < j →
        Tendsto (fun t => ∫ x, (varpi j t x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
        Tendsto (fun t => ∫ x, (varpiStar j t x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) ∧
      (∀ j, 0 < j → ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ →
        (∀ᶠ t in atTop, ∀ x ∈ K, |varpi j t x| < δ) ∧
        (∀ᶠ t in atTop, ∀ x ∈ K, |varpiStar j t x| < δ)) ∧
      ∀ j k, 0 < j → j ≤ k → ∀ t, 0 < t → ∀ x,
        varpi k t x ≤ varpi j t x ∧ varpiStar k t x ≤ varpiStar j t x := by
  classical
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hconf⟩
    exact ⟨c, C, hc, hC, hconf⟩
  let ARef : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨GKEK.momentumReflection ⁻¹' A.1,
      GKEK.Internal.Capacity.momentumReflectionDomainClosure A.1 A.2⟩
  let BRef : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨GKEK.momentumReflection ⁻¹' B.1,
      GKEK.Internal.Capacity.momentumReflectionDomainClosure B.1 B.2⟩
  have hABRef : Disjoint ARef.1 BRef.1 := by
    change Disjoint (GKEK.momentumReflection ⁻¹' A.1)
      (GKEK.momentumReflection ⁻¹' B.1)
    exact Disjoint.preimage GKEK.momentumReflection hAB
  have hAImage' : GKEK.momentumReflection '' A.1 =
      GKEK.momentumReflection ⁻¹' A.1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change GKEK.momentumReflection (GKEK.momentumReflection y) ∈ A.1
      simpa only [pdeAbsorptionReflection_involutive] using hy
    · intro hx
      change GKEK.momentumReflection x ∈ A.1 at hx
      exact ⟨GKEK.momentumReflection x, hx, pdeAbsorptionReflection_involutive x⟩
  have hBImage' : GKEK.momentumReflection '' B.1 =
      GKEK.momentumReflection ⁻¹' B.1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change GKEK.momentumReflection (GKEK.momentumReflection y) ∈ B.1
      simpa only [pdeAbsorptionReflection_involutive] using hy
    · intro hx
      change GKEK.momentumReflection x ∈ B.1 at hx
      exact ⟨GKEK.momentumReflection x, hx, pdeAbsorptionReflection_involutive x⟩
  have hAImage : GKEK.momentumReflection '' A.1 = ARef.1 := by
    simpa [ARef] using hAImage'
  have hBImage : GKEK.momentumReflection '' B.1 = BRef.1 := by
    simpa [BRef] using hBImage'
  have hAInteriorImage :
      GKEK.momentumReflection '' interior A.1 = interior ARef.1 := by
    calc
      GKEK.momentumReflection '' interior A.1 =
          interior (GKEK.momentumReflection '' A.1) := by
            simpa only [pdeAbsorptionReflectionHomeomorph_apply] using
              (pdeAbsorptionReflectionHomeomorph d).image_interior A.1
      _ = interior ARef.1 := by rw [hAImage]
  have hBInteriorImage :
      GKEK.momentumReflection '' interior B.1 = interior BRef.1 := by
    calc
      GKEK.momentumReflection '' interior B.1 =
          interior (GKEK.momentumReflection '' B.1) := by
            simpa only [pdeAbsorptionReflectionHomeomorph_apply] using
              (pdeAbsorptionReflectionHomeomorph d).image_interior B.1
      _ = interior BRef.1 := by rw [hBImage]
  have hInteriorImage :
      GKEK.momentumReflection '' interior A.1 ∪
          GKEK.momentumReflection '' interior B.1 =
        interior ARef.1 ∪ interior BRef.1 := by
    rw [hAInteriorImage, hBInteriorImage]
  have hSelected : ∀ r : {r : ℝ // 0 < r},
      ∃ v vStar : ℝ → GKEK.Phase d → ℝ, ∃ h hStar : GKEK.Phase d → ℝ,
        (∀ T, 0 < T →
          IsKineticCauchySolution .forward U γ ε T (fun _ => 1) (fun _ => 0)
            (fun x => r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x)
            v ∧
          IsKineticCauchySolution .adjoint U γ ε T (fun _ => 1) (fun _ => 0)
            (fun x => r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x)
            vStar) ∧
        ContinuousOn (Function.uncurry v)
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        ContinuousOn (Function.uncurry vStar)
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        (∀ t s, 0 < t → 0 < s → ∀ x,
          0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1 ∧
          0 ≤ vStar (t + s) x ∧ vStar (t + s) x ≤ vStar t x ∧ vStar t x ≤ 1) ∧
        (∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)) ∧
          Tendsto (fun t => vStar t x) atTop (𝓝 (hStar x))) ∧
        Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
          atTop (𝓝 0) ∧
        Tendsto (fun t => ∫ x, (vStar t x - hStar x) ^ 2 ∂GKEK.gibbs U ε)
          atTop (𝓝 0) ∧
        MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
        MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro r
    exact GKEK.Internal.Capacity.pdeAbsorptionDecreasingTimeLimit
      hd U hUlip hUnonneg hUconf γ ε r.1 hγ hε r.2 A B hAB
  choose v vStar h hStar hstrip hcont hcontStar hdecreasing hpoint
    hL2 hL2Star hmem hmemStar using hSelected
  let vRef (r : {r : ℝ // 0 < r}) : ℝ → GKEK.Phase d → ℝ :=
    fun t x => vStar r t (GKEK.momentumReflection x)
  let hRef (r : {r : ℝ // 0 < r}) : GKEK.Phase d → ℝ :=
    fun x => hStar r (GKEK.momentumReflection x)
  have hTransfer := GKEK.Internal.Cauchy.kineticAdjointTransfer
    hd U γ ε hγ hε
  rcases hTransfer with ⟨hBasic, _hStationary, _hParabolic, _hGradient,
    _hCauchy, hPenalty⟩
  rcases hBasic with ⟨_hMap, _hDensity, _hInvolutive, _hContinuity,
    hMemLpReflection, _hOrder, _hUniform⟩
  have hUMeas : Measurable U := hUlip.continuous.measurable
  have hstarRefStrip : ∀ r : {r : ℝ // 0 < r}, ∀ T, 0 < T →
      IsKineticCauchySolution .forward U γ ε T (fun _ => 1) (fun _ => 0)
        (fun x => r.1 *
          (interior ARef.1 ∪ interior BRef.1).indicator (fun _ => 1) x)
        (vRef r) := by
    intro r T hT
    have hAdj := (hstrip r T hT).2
    have hAdj' : IsKineticCauchySolution .adjoint U γ ε T
        (fun _ => 1) (fun _ => 0)
        (fun x => r.1 * Set.indicator (interior A.1 ∪ interior B.1)
          (fun _ => (1 : ℝ)) x) (vStar r) := by
      simpa using hAdj
    have hTransferRate := hPenalty T hT hUlip hUnonneg hConf r.1 r.2
      (interior A.1) (interior B.1)
      isOpen_interior.measurableSet isOpen_interior.measurableSet
      (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (vStar r)
    have hForward := hTransferRate.mpr hAdj'
    have hForward' : IsKineticCauchySolution .forward U γ ε T
        (fun _ => 1) (fun _ => 0)
        (fun x => r.1 *
          (interior ARef.1 ∪ interior BRef.1).indicator (fun _ => 1) x)
        (vRef r) := by
      simpa [vRef, hInteriorImage] using hForward
    exact hForward'
  have hcontRef (r : {r : ℝ // 0 < r}) :
      ContinuousOn (Function.uncurry (vRef r))
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    simpa [vRef] using pdeAbsorptionReflectedContinuous
      (vStar r) (hcontStar r)
  have hpointRef (r : {r : ℝ // 0 < r}) (x : GKEK.Phase d) :
      Tendsto (fun t => vRef r t x) atTop (𝓝 (hRef r x)) := by
    simpa [vRef, hRef] using (hpoint r (GKEK.momentumReflection x)).2
  have hdecreasingRef (r : {r : ℝ // 0 < r}) :
      ∀ t s, 0 < t → 0 < s → ∀ x,
        0 ≤ vRef r (t + s) x ∧ vRef r (t + s) x ≤ vRef r t x ∧
          vRef r t x ≤ 1 := by
    intro t s ht hs x
    rcases hdecreasing r t s ht hs (GKEK.momentumReflection x) with
      ⟨_, _, _, hnonneg, hmono, hbound⟩
    exact ⟨hnonneg, hmono, hbound⟩
  have hmemRef (r : {r : ℝ // 0 < r}) :
      MemLp (hRef r) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    (hMemLpReflection (hStar r) hUMeas (hmemStar r)).1
  have hL2Ref (r : {r : ℝ // 0 < r}) :
      Tendsto (fun t => ∫ x, (vRef r t x - hRef r x) ^ 2
        ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    have hEq (t : ℝ) (ht : 0 < t) :
        (∫ x, (vRef r t x - hRef r x) ^ 2 ∂GKEK.gibbs U ε) =
          ∫ x, (vStar r t x - hStar r x) ^ 2 ∂GKEK.gibbs U ε := by
      have hT : 0 < t + 1 := by linarith
      have htime : t ∈ Icc 0 (t + 1) := ⟨le_of_lt ht, by linarith⟩
      have hsol := (hstrip r (t + 1) hT).2
      have hdiff : MemLp (fun x => vStar r t x - hStar r x)
          (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
        (hsol.slice_L2 t htime).sub (hmemStar r)
      have hreflect := hMemLpReflection
        (fun x => vStar r t x - hStar r x) hUMeas hdiff
      calc
        (∫ x, (vRef r t x - hRef r x) ^ 2 ∂GKEK.gibbs U ε) =
            ∫ x, ((fun x => vStar r t x - hStar r x)
              (GKEK.momentumReflection x)) ^ 2 ∂GKEK.gibbs U ε := by
                apply integral_congr_ae
                filter_upwards with x
                rfl
        _ = ∫ x, (vStar r t x - hStar r x) ^ 2
              ∂GKEK.gibbs U ε := hreflect.2
    have hpos : ∀ᶠ t : ℝ in atTop, 0 < t :=
      Filter.eventually_atTop.2 ⟨1, fun t ht => by linarith⟩
    have hEqEventually :
        (fun t => ∫ x, (vRef r t x - hRef r x) ^ 2 ∂GKEK.gibbs U ε) =ᶠ[atTop]
          (fun t => ∫ x, (vStar r t x - hStar r x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [hpos] with t ht
      exact hEq t ht
    exact Tendsto.congr' hEqEventually.symm (hL2Star r)
  have hdecayForward (r : {r : ℝ // 0 < r}) :
      Tendsto (fun t => ∫ x, (v r t x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) := by
    have hdecF : ∀ t s, 0 < t → 0 < s → ∀ x,
        0 ≤ v r (t + s) x ∧ v r (t + s) x ≤ v r t x ∧ v r t x ≤ 1 := by
      intro t s ht hs x
      rcases hdecreasing r t s ht hs x with ⟨hnonneg, hmono, hbound, _, _, _⟩
      exact ⟨hnonneg, hmono, hbound⟩
    rcases GKEK.Internal.Capacity.pdeAbsorptionZeroDissipationLimit
        hd U hUlip hUnonneg hUconf γ ε r.1 hγ hε r.2 A B hAB
        (v r) (h r) (fun T hT => (hstrip r T hT).1) (hcont r) hdecF
        (fun x => (hpoint r x).1) (hL2 r) (hmem r) with
      ⟨_G, _hGweak, _hGmem, _hWindow, hzero⟩
    exact (GKEK.Internal.Capacity.pdeAbsorptionVanishingConstant
      hd U hUlip hUnonneg hUconf γ ε r.1 hγ hε r.2 A B hAB
      (v r) (h r) (fun T hT => (hstrip r T hT).1) (hcont r)
      (fun x => (hpoint r x).1) (hL2 r) (hmem r) hzero).2
  have hdecayReflected (r : {r : ℝ // 0 < r}) :
      Tendsto (fun t => ∫ x, (vRef r t x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) := by
    have hdecF := hdecreasingRef r
    rcases GKEK.Internal.Capacity.pdeAbsorptionZeroDissipationLimit
        hd U hUlip hUnonneg hUconf γ ε r.1 hγ hε r.2 ARef BRef hABRef
        (vRef r) (hRef r) (hstarRefStrip r) (hcontRef r) hdecF
        (hpointRef r) (hL2Ref r) (hmemRef r) with
      ⟨_G, _hGweak, _hGmem, _hWindow, hzero⟩
    exact (GKEK.Internal.Capacity.pdeAbsorptionVanishingConstant
      hd U hUlip hUnonneg hUconf γ ε r.1 hγ hε r.2 ARef BRef hABRef
      (vRef r) (hRef r) (hstarRefStrip r) (hcontRef r)
      (hpointRef r) (hL2Ref r) (hmemRef r) hzero).2
  have hdecayStar (r : {r : ℝ // 0 < r}) :
      Tendsto (fun t => ∫ x, (vStar r t x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) := by
    have hSqEq (t : ℝ) (ht : 0 < t) :
        (∫ x, (vRef r t x) ^ 2 ∂GKEK.gibbs U ε) =
          ∫ x, (vStar r t x) ^ 2 ∂GKEK.gibbs U ε := by
      have hT : 0 < t + 1 := by linarith
      have htime : t ∈ Icc 0 (t + 1) := ⟨le_of_lt ht, by linarith⟩
      have hsol := (hstrip r (t + 1) hT).2
      have hreflect := hMemLpReflection (vStar r t) hUMeas
        (hsol.slice_L2 t htime)
      calc
        (∫ x, (vRef r t x) ^ 2 ∂GKEK.gibbs U ε) =
            ∫ x, ((vStar r t) (GKEK.momentumReflection x)) ^ 2
              ∂GKEK.gibbs U ε := by
                apply integral_congr_ae
                filter_upwards with x
                rfl
        _ = ∫ x, (vStar r t x) ^ 2 ∂GKEK.gibbs U ε := hreflect.2
    have hpos : ∀ᶠ t : ℝ in atTop, 0 < t :=
      Filter.eventually_atTop.2 ⟨1, fun t ht => by linarith⟩
    have hEqEventually :
        (fun t => ∫ x, (vRef r t x) ^ 2 ∂GKEK.gibbs U ε) =ᶠ[atTop]
          (fun t => ∫ x, (vStar r t x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [hpos] with t ht
      exact hSqEq t ht
    exact Tendsto.congr' hEqEventually (hdecayReflected r)
  let varpi : ℝ → ℝ → GKEK.Phase d → ℝ := fun j =>
    if hj : 0 < j then v ⟨j, hj⟩ else fun _ _ => 0
  let varpiStar : ℝ → ℝ → GKEK.Phase d → ℝ := fun j =>
    if hj : 0 < j then vStar ⟨j, hj⟩ else fun _ _ => 0
  refine ⟨varpi, varpiStar, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj T hT
    refine ⟨?_, ?_⟩
    · simpa [varpi, hj] using (hstrip ⟨j, hj⟩ T hT).1
    · simpa [varpiStar, hj] using (hstrip ⟨j, hj⟩ T hT).2
  · intro j hj
    exact ⟨by simpa [varpi, hj] using hcont ⟨j, hj⟩,
      by simpa [varpiStar, hj] using hcontStar ⟨j, hj⟩⟩
  · intro j hj t s ht hs x
    rcases hdecreasing ⟨j, hj⟩ t s ht hs x with
      ⟨hf0, hfm, hfb, hs0, hsm, hsb⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [varpi, hj] using hf0
    · simpa [varpi, hj] using hfm
    · simpa [varpi, hj] using hfb
    · simpa [varpiStar, hj] using hs0
    · simpa [varpiStar, hj] using hsm
    · simpa [varpiStar, hj] using hsb
  · intro j hj
    exact ⟨by simpa [varpi, hj] using hdecayForward ⟨j, hj⟩,
      by simpa [varpiStar, hj] using hdecayStar ⟨j, hj⟩⟩
  · intro j hj K hK δ hδ
    have hlocalForward := GKEK.Internal.Capacity.pdeAbsorptionLocalUniformDecay
      hd U hUlip hUnonneg hUconf γ ε j hγ hε hj A B hAB (v ⟨j, hj⟩)
      (fun T hT => (hstrip ⟨j, hj⟩ T hT).1) (hcont ⟨j, hj⟩)
      (hdecayForward ⟨j, hj⟩) K hK δ hδ
    have hlocalReflected := GKEK.Internal.Capacity.pdeAbsorptionLocalUniformDecay
      hd U hUlip hUnonneg hUconf γ ε j hγ hε hj ARef BRef hABRef
      (vRef ⟨j, hj⟩) (hstarRefStrip ⟨j, hj⟩) (hcontRef ⟨j, hj⟩)
      (hdecayReflected ⟨j, hj⟩)
    have hRcompact : IsCompact (GKEK.momentumReflection '' K) := by
      simpa only [pdeAbsorptionReflectionHomeomorph_apply] using
        hK.image (pdeAbsorptionReflectionHomeomorph d).continuous
    have hlocalStar : ∀ᶠ t in atTop, ∀ x ∈ K,
        |vStar ⟨j, hj⟩ t x| < δ := by
      filter_upwards [hlocalReflected (GKEK.momentumReflection '' K)
        hRcompact δ hδ] with t ht x hx
      have hxR : GKEK.momentumReflection x ∈ GKEK.momentumReflection '' K :=
        ⟨x, hx, rfl⟩
      have hbound := ht (GKEK.momentumReflection x) hxR
      simpa [vRef, pdeAbsorptionReflection_involutive] using hbound
    exact ⟨by simpa [varpi, hj] using hlocalForward,
      by simpa [varpiStar, hj] using hlocalStar⟩
  · intro j k hj hjk t ht x
    have hk : 0 < k := lt_of_lt_of_le hj hjk
    have hForwardOrder := pdeAbsorptionOrderedRates hd .forward U hUlip
      hUnonneg hUconf γ ε hγ hε A B v
      (fun r T hT => (hstrip r T hT).1) hcont
      ⟨j, hj⟩ ⟨k, hk⟩ hjk t ht x
    have hAdjointOrder := pdeAbsorptionOrderedRates hd .adjoint U hUlip
      hUnonneg hUconf γ ε hγ hε A B vStar
      (fun r T hT => (hstrip r T hT).2) hcontStar
      ⟨j, hj⟩ ⟨k, hk⟩ hjk t ht x
    exact ⟨by simpa [varpi, hj, hk] using hForwardOrder,
      by simpa [varpiStar, hj, hk] using hAdjointOrder⟩

end GKEK.Internal.Capacity

end
