/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecay
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacitySplitLiftingSource
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryAsCauchy
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.PenaltyData
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.SmoothStationary
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.CauchyWeakSub
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.CauchySub
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.CauchyAEBound
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.RecombinedStrip

/-! # Homogeneous envelope for the kinetic boundary lifting error -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

/-- Equation (ca:eq:pde-lifting-selection): select the shared forward and adjoint homogeneous
absorption envelopes used to control the lifting error. -/
theorem pdeLiftingSelectionAbsorptionEnvelope {d : ℕ} (hd : 1 ≤ d)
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
  exact pdeAbsorptionDecay hd U hUlip hUnonneg hUconf γ ε hγ hε A B hAB

private theorem pdeLiftingSelectionVolumeAbsolutelyContinuousGibbs {d : ℕ}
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

private theorem pdeLiftingSelectionAEOrderPointwise {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f ≤ᵐ[GKEK.gibbs U ε] g) : ∀ x, f x ≤ g x := by
  have hVolGibbs := pdeLiftingSelectionVolumeAbsolutelyContinuousGibbs U ε hUlip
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
  have hVnull : volume S = 0 := hVolGibbs hSnull
  exact (ne_of_gt hSpositive) hVnull

private theorem pdeLiftingSelectionContinuousPositiveTimeSlice {d : ℕ}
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

private theorem pdeLiftingSelectionPointwiseDifferenceBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hUlip : LocallyLipschitz U)
    (h : GKEK.Phase d → ℝ) (V ϖ : ℝ → GKEK.Phase d → ℝ)
    (hh : Continuous h) (hV : Continuous (V T)) (hϖ : Continuous (ϖ T))
    (hVϖ : V T - h ≤ᵐ[GKEK.gibbs U ε] ϖ T)
    (hhVϖ : h - V T ≤ᵐ[GKEK.gibbs U ε] ϖ T) :
    ∀ x, |h x - V T x| ≤ ϖ T x := by
  have hVpoint : ∀ x, V T x - h x ≤ ϖ T x :=
    pdeLiftingSelectionAEOrderPointwise U ε hUlip (fun x => V T x - h x)
      (ϖ T) (hV.sub hh) hϖ hVϖ
  have hhpoint : ∀ x, h x - V T x ≤ ϖ T x :=
    pdeLiftingSelectionAEOrderPointwise U ε hUlip (fun x => h x - V T x)
      (ϖ T) (hh.sub hV) hϖ hhVϖ
  intro x
  rw [abs_le]
  constructor
  · linarith [hVpoint x]
  · exact hhpoint x

/-- Equation (ca:eq:pde-lifting-selection): the same selected forward and adjoint absorption
envelopes bound every positive-time split-source lifting error, and are ordered by the penalty
parameter. -/
theorem pdeLiftingSelection {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (f : GKEK.Phase d → ℝ)
    (hf : GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hk hkStar : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hk01 : ∀ j x, 0 ≤ (hk j).1 x ∧ (hk j).1 x ≤ 1 ∧
      0 ≤ (hkStar j).1 x ∧ (hkStar j).1 x ≤ 1)
    (hkeq : ∀ j, WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk j).1
      (fun x => j.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x *
          (hk j).1 x))
    (hkeqStar : ∀ j, WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar j).1
      (fun x => j.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x *
          (hkStar j).1 x))
    (wPlus wMinus wPlusStar wMinusStar : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ (j : {r : ℝ // 0 < r}) (T : ℝ), 0 < T →
      IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
        (fun z => max (GKEK.generator U γ ε (fun y => f y.2) (0, z.2)) 0)
        (fun x => j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wPlus j.1 t) ∧
      IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
        (fun z => max (-(GKEK.generator U γ ε (fun y => f y.2) (0, z.2))) 0)
        (fun x => j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wMinus j.1 t) ∧
      IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
        (fun z => max (GKEK.adjOp U γ ε (fun y => f y.2) (0, z.2)) 0)
        (fun x => j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wPlusStar j.1 t) ∧
      IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
        (fun z => max (-(GKEK.adjOp U γ ε (fun y => f y.2) (0, z.2))) 0)
        (fun x => j.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
        (fun t => wMinusStar j.1 t))
    (hSplitCont : ∀ j, 0 < j →
      ContinuousOn (Function.uncurry (wPlus j)) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (wMinus j)) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (wPlusStar j)) (Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (wMinusStar j)) (Ioi 0 ×ˢ Set.univ)) :
    ∃ varpi varpiStar : ℝ → ℝ → GKEK.Phase d → ℝ,
      (∀ j, 0 < j → ∀ T, 0 < T →
        IsKineticCauchySolution .forward U γ ε T (fun _ => 1) (fun _ => 0)
          (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
          (fun t => varpi j t) ∧
        IsKineticCauchySolution .adjoint U γ ε T (fun _ => 1) (fun _ => 0)
          (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
          (fun t => varpiStar j t)) ∧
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
      (∀ j k, 0 < j → j ≤ k → ∀ t, 0 < t → ∀ x,
        varpi k t x ≤ varpi j t x ∧ varpiStar k t x ≤ varpiStar j t x) ∧
      (∀ (j k : {r : ℝ // 0 < r}) (T : ℝ), 0 < j.1 → j ≤ k → 0 < T → ∀ x,
        |(hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x| ≤ varpi k.1 T x ∧
        varpi k.1 T x ≤ varpi j.1 T x ∧
        |(hkStar k).1 x - f x - wPlusStar k.1 T x + wMinusStar k.1 T x| ≤
          varpiStar k.1 T x ∧
        varpiStar k.1 T x ≤ varpiStar j.1 T x) := by
  classical
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  have hUconf' : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, hc, C, hC, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconf⟩
  obtain ⟨varpi, varpiStar, hEnvSol, hEnvCont, hEnvBounds, hEnvL2,
      hEnvCompact, hEnvRate⟩ :=
    pdeLiftingSelectionAbsorptionEnvelope hd U hUlip hU0 hUconf' γ ε hγ hε A B hAB
  refine ⟨varpi, varpiStar, hEnvSol, hEnvCont, hEnvBounds, hEnvL2, hEnvCompact,
    hEnvRate, ?_⟩
  intro j k T hj hle hT x
  have hTerm := kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf' γ ε hγ hε
    A.1 B.1 A.2 B.2
  have hAint := hTerm.2.2.2.2.1
  let κ : GKEK.Phase d → ℝ := fun x =>
    k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let a : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x
  have hPenalty := pde_lifting_penalty_data A B f hf hAint k.1 k.2
  change EssentiallyBoundedOn volume Set.univ κ ∧
    (∀ᵐ x ∂volume, 0 ≤ κ x) ∧
    EssentiallyBoundedOn volume Set.univ a ∧
    a =ᵐ[volume] (fun x => κ x * f x) at hPenalty
  rcases hPenalty with ⟨hκBound, hκNonneg, haBound, haκ⟩
  have hW := hw k T hT
  have hPlus := hW.1
  have hMinus := hW.2.1
  have hPlusStar := hW.2.2.1
  have hMinusStar := hW.2.2.2
  have hV : IsKineticCauchySolution .forward U γ ε T f
      (fun z => a z.2) κ (fun t x => f x + wPlus k.1 t x - wMinus k.1 t x) :=
    pde_lifting_recombined_strip .forward hd U γ ε T hγ hε hUlip hU0 hConf f a κ
      hf.1 haκ (fun t x => wPlus k.1 t x) (fun t x => wMinus k.1 t x) hPlus hMinus
  have hVStar : IsKineticCauchySolution .adjoint U γ ε T f
      (fun z => a z.2) κ (fun t x => f x + wPlusStar k.1 t x - wMinusStar k.1 t x) :=
    pde_lifting_recombined_strip .adjoint hd U γ ε T hγ hε hUlip hU0 hConf f a κ
      hf.1 haκ (fun t x => wPlusStar k.1 t x) (fun t x => wMinusStar k.1 t x)
      hPlusStar hMinusStar
  have hkBound : EssentiallyBoundedOn volume Set.univ (hk k).1 := by
    unfold EssentiallyBoundedOn
    apply memLp_top_of_bound
      ((hk k).continuous.measurable.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) 1
    filter_upwards with y
    rw [Real.norm_eq_abs]
    rw [abs_le]
    exact ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (hk01 k y).1,
      (hk01 k y).2.1⟩
  have hkStarBound : EssentiallyBoundedOn volume Set.univ (hkStar k).1 := by
    unfold EssentiallyBoundedOn
    apply memLp_top_of_bound
      ((hkStar k).continuous.measurable.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) 1
    filter_upwards with y
    rw [Real.norm_eq_abs]
    rw [abs_le]
    exact ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (hk01 k y).2.2.1,
      (hk01 k y).2.2.2⟩
  have hstat : WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1
      (fun y => a y - κ y * (hk k).1 y) := by
    simpa [a, κ] using hkeq k
  have hStationary := GKEK.Internal.Cauchy.pdeKineticEvolutionStationaryAsCauchy
    hd U γ ε T hγ hε hT
    hUlip hU0 hConf κ (hk k).1 a hκBound hκNonneg hkBound haBound hstat
  have hstatStar : WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar k).1
      (fun y => a y - κ y * (hkStar k).1 y) := by
    simpa [a, κ] using hkeqStar k
  have hAdjointStationary :=
    (GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives
      hd U γ ε hγ hε hUlip).2.2.2.1
  have hStationaryStar := hAdjointStationary (hkStar k).1 κ a hkStarBound hκBound
    hκNonneg haBound hstatStar T hT hU0 hConf
  have hfDiff : ∀ᵐ y ∂GKEK.gibbs U ε, |f y - (hk k).1 y| ≤ 1 := by
    filter_upwards [] with y
    rw [abs_le]
    constructor
    · linarith [(hf01 y).1, (hk01 k y).2.1]
    · linarith [(hf01 y).2, (hk01 k y).1]
  have hfDiffStar : ∀ᵐ y ∂GKEK.gibbs U ε, |f y - (hkStar k).1 y| ≤ 1 := by
    filter_upwards [] with y
    rw [abs_le]
    constructor
    · linarith [(hf01 y).1, (hk01 k y).2.2.2]
    · linarith [(hf01 y).2, (hk01 k y).2.2.1]
  have hVarpi := hEnvSol k.1 k.2 T hT
  have hVarpiStar := hEnvSol k.1 k.2 T hT |>.2
  have hCompare := pde_lifting_cauchy_ae_bound .forward hd U γ ε T hγ hε hUlip hU0
    hConf f (hk k).1 κ (fun z => a z.2)
    (fun t x => f x + wPlus k.1 t x - wMinus k.1 t x)
    (fun _ x => (hk k).1 x) (varpi k.1) hV hStationary hVarpi.1 hfDiff
  have hCompareStar := pde_lifting_cauchy_ae_bound .adjoint hd U γ ε T hγ hε hUlip hU0
    hConf f (hkStar k).1 κ (fun z => a z.2)
    (fun t x => f x + wPlusStar k.1 t x - wMinusStar k.1 t x)
    (fun _ x => (hkStar k).1 x) (varpiStar k.1) hVStar hStationaryStar
    hVarpiStar hfDiffStar
  have hSplitCont' := hSplitCont k k.2
  have hPlusSlice : Continuous (wPlus k.1 T) :=
    pdeLiftingSelectionContinuousPositiveTimeSlice (fun t => wPlus k.1 t)
      hSplitCont'.1 hT
  have hMinusSlice : Continuous (wMinus k.1 T) :=
    pdeLiftingSelectionContinuousPositiveTimeSlice (fun t => wMinus k.1 t)
      hSplitCont'.2.1 hT
  have hPlusStarSlice : Continuous (wPlusStar k.1 T) :=
    pdeLiftingSelectionContinuousPositiveTimeSlice (fun t => wPlusStar k.1 t)
      hSplitCont'.2.2.1 hT
  have hMinusStarSlice : Continuous (wMinusStar k.1 T) :=
    pdeLiftingSelectionContinuousPositiveTimeSlice (fun t => wMinusStar k.1 t)
      hSplitCont'.2.2.2 hT
  have hLiftCont : Continuous (fun y => f y + wPlus k.1 T y - wMinus k.1 T y) :=
    (hf.1.1.continuous.add hPlusSlice).sub hMinusSlice
  have hLiftStarCont : Continuous (fun y => f y + wPlusStar k.1 T y -
      wMinusStar k.1 T y) := (hf.1.1.continuous.add hPlusStarSlice).sub hMinusStarSlice
  have hVarpiSlice : Continuous (varpi k.1 T) :=
    pdeLiftingSelectionContinuousPositiveTimeSlice (fun t => varpi k.1 t)
      (hEnvCont k.1 k.2).1 hT
  have hVarpiStarSlice : Continuous (varpiStar k.1 T) :=
    pdeLiftingSelectionContinuousPositiveTimeSlice (fun t => varpiStar k.1 t)
      (hEnvCont k.1 k.2).2 hT
  have hPoint := pdeLiftingSelectionPointwiseDifferenceBound U ε T hUlip (hk k).1
    (fun t y => f y + wPlus k.1 t y - wMinus k.1 t y) (varpi k.1)
    (hk k).continuous hLiftCont hVarpiSlice hCompare.1 hCompare.2
  have hPointStar := pdeLiftingSelectionPointwiseDifferenceBound U ε T hUlip (hkStar k).1
    (fun t y => f y + wPlusStar k.1 t y - wMinusStar k.1 t y) (varpiStar k.1)
    (hkStar k).continuous hLiftStarCont hVarpiStarSlice hCompareStar.1 hCompareStar.2
  have hRate := hEnvRate j.1 k.1 hj hle T hT x
  refine ⟨?_, hRate.1, ?_, hRate.2⟩
  · have hEq : (hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x =
        (hk k).1 x - (f x + wPlus k.1 T x - wMinus k.1 T x) := by ring
    rw [hEq]
    exact hPoint x
  · have hEq : (hkStar k).1 x - f x - wPlusStar k.1 T x + wMinusStar k.1 T x =
        (hkStar k).1 x - (f x + wPlusStar k.1 T x - wMinusStar k.1 T x) := by ring
    rw [hEq]
    exact hPointStar x

end GKEK.Internal.Capacity

end
