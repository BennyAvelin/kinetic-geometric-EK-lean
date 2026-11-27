/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqPotentialSelection
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoft
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence

/-! # Adjoint finite-penalty equation and energy class -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Two continuous functions that agree `GKEK.gibbs U ε`-almost everywhere are equal. (The same
argument as the private helper of equation (eq:potential-selection), which cannot be imported: the
Gibbs measure is `volume` weighted by a strictly positive continuous density.) -/
private theorem finitePenalty_eq_of_gibbs_ae {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ)
    {f g : GKEK.Phase d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[GKEK.gibbs U ε] g) : f = g := by
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρmeas : Measurable ρ := by
    change Measurable (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
    have hUcont : Continuous U := hUlip.continuous
    have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
      exact continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
      exact continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUcont.comp hqcont).add ((hpcont.norm.pow 2).div_const 2)
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (hham.measurable.neg.div_const ε))
  have hρne : ∀ x, ρ x ≠ 0 := by
    intro x
    apply ne_of_gt
    change 0 < ENNReal.ofReal (GKEK.gibbsDensity U ε x)
    rw [GKEK.gibbsDensity]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hfe : f =ᵐ[volume] g := by
    change ∀ᵐ x ∂volume.withDensity ρ, f x = g x at hfg
    rw [ae_withDensity_iff hρmeas] at hfg
    filter_upwards [hfg] with x hx
    exact hx (hρne x)
  ext x
  exact congrFun (Measure.eq_of_ae_eq hfe hf hg) x

private theorem finitePenalty_continuous_slice {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ) (t : ℝ) (ht : 0 < t)
    (hv : ContinuousOn (fun z : ℝ × GKEK.Phase d => v z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    Continuous (v t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hpoint : ContinuousAt (fun z : ℝ × GKEK.Phase d => v z.1 z.2) (t, x) :=
    hv.continuousAt (x := (t, x)) <|
      IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) (by exact ⟨ht, Set.mem_univ x⟩)
  have hmap : ContinuousAt (fun y : GKEK.Phase d => (t, y)) x :=
    continuousAt_const.prodMk continuousAt_id
  simpa only [Function.comp_def] using hpoint.comp hmap

private theorem finitePenalty_indicator_norm_le {α : Type*} (k : ℝ) (hk : 0 ≤ k)
    (S : Set α) (x : α) :
    ‖k * S.indicator (fun _ => (1 : ℝ)) x‖ ≤ k := by
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem, hx, abs_of_nonneg hk]
  · simp [Set.indicator, hx, hk]

/-- For every rate `k > 0` and either operator direction, the zero-datum whole-space Cauchy problem
with source `k 1_A` and absorption `k 1_{A° ∪ B°}` has a solution, and any two solutions agree
`GKEK.gibbs U ε`-almost everywhere at every time `t ≥ 0` (item (item:cauchy-existence), used here to
identify the evolution supplied by the appendix with the given one). -/
private theorem finitePenalty_cauchy_exists {d : ℕ} (hd : 0 < d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (k : {r : ℝ // 0 < r}) :
    ∃ u : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip hU_nonneg
        hU_confined γ hγ ε hε (fun _ => 0)
        (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1)
          (fun _ => (1 : ℝ)) x) u ∧
      ∀ v, GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip hU_nonneg
        hU_confined γ hγ ε hε (fun _ => 0)
        (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1)
          (fun _ => (1 : ℝ)) x) v →
        ∀ t, 0 ≤ t → u t =ᵐ[GKEK.gibbs U ε] v t := by
  let κ : GKEK.Phase d → ℝ :=
    fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x
  let g : ℝ × GKEK.Phase d → ℝ :=
    fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2
  have hA_closed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hκ_meas_global : Measurable κ :=
    measurable_const.mul <| Measurable.indicator measurable_const
      (measurableSet_interior.union measurableSet_interior)
  have hg_meas_global : Measurable g :=
    measurable_const.mul <|
      (Measurable.indicator measurable_const hA_closed.measurableSet).comp measurable_snd
  have hf_meas : GKEK.MeasurableOnDomain Set.univ (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun _ : {x : GKEK.Phase d // x ∈ Set.univ} => (0 : ℝ))
    exact measurable_const
  have hκ_meas : GKEK.MeasurableOnDomain Set.univ κ := by
    unfold GKEK.MeasurableOnDomain
    exact hκ_meas_global.comp measurable_subtype_coe
  have hg_meas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.MeasurableOnDomain
    exact hg_meas_global.comp measurable_subtype_coe
  have hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const (μ := volume.restrict Set.univ) (0 : ℝ)
  have hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_of_bound (μ := volume.restrict Set.univ)
      hκ_meas_global.aestronglyMeasurable k.1
      (Filter.Eventually.of_forall fun x =>
        finitePenalty_indicator_norm_le k.1 k.2.le _ x)
  have hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_of_bound
      (μ := volume.restrict (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
      hg_meas_global.aestronglyMeasurable k.1
      (Filter.Eventually.of_forall fun z =>
        finitePenalty_indicator_norm_le k.1 k.2.le A.1 z.2)
  have hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simp [κ, hx, k.2.le]
    · simp [κ, hx]
  obtain ⟨u, hu, huniq, _⟩ :=
    GKEK.Internal.Wells.cauchy_existence hd direction U hU_lip hU_nonneg
      hU_confined γ ε hγ hε (fun _ => 0) g κ hf_meas hg_meas hκ_meas
      hf_bound hg_bound hκ_bound hκ_nonneg
  exact ⟨u, hu, huniq⟩

-- The target keeps the full source geometry (minima, radii, balls, wells) as hypotheses.
set_option linter.unusedVariables false in
/-- Equation (eq:finite-penalty-equation). The pointwise infinite-time limit `hstar` of the
continuous positive-time representative of the adjoint finite-penalty evolution takes values in
`[0,1]`, has a Gibbs-`L²` weak momentum gradient, and solves `-ℒ*_ε h* + k 1_{A° ∪ B°} h* = k 1_A`
weakly on the whole phase space.

Proof: the finite-penalty Lemma (ca:lem:kinetic-soft) produces the canonical equilibrium
`(hkStar k).1` with these properties and with the continuous positive-time representative of the
evolution as a limit; uniqueness of the whole-space Cauchy solution (item (item:cauchy-existence))
and continuity identify the given representative with it, so `hstar` is that equilibrium. -/
theorem finite_penalty_equation {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hqa_min : IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b)
    (hqab : q_a ≠ q_b) (hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε lam r_a r_b : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hra : 0 < r_a) (hrb : 0 < r_b)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (k : {k : ℝ // 0 < k}) (ustar ustarRep : ℝ → GKEK.Phase d → ℝ)
    (hustar : GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip hU_nonneg
      hU_confined γ hγ ε hε (fun _ => 0)
      (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x)
      ustar)
    (hrep_cont : ContinuousOn (fun z : ℝ × GKEK.Phase d => ustarRep z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hrep_slice : ∀ t, 0 < t → ustarRep t =ᵐ[GKEK.gibbs U ε] ustar t)
    (hstar : GKEK.Phase d → ℝ)
    (hstar_limit : ∀ x, Filter.Tendsto (fun t => ustarRep t x) Filter.atTop (𝓝 (hstar x))) :
    (∀ x, 0 ≤ hstar x ∧ hstar x ≤ 1) ∧
    (∃ G : GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientOn Set.univ hstar G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hstar
      (fun x => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) x -
        (k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x) *
          hstar x) := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨f, hf, -⟩ := GKEK.Internal.Capacity.kineticSelectedFamily
    hd' U hU_lip hU_nonneg hUconf γ ε hγ hε A B hAB
  choose uF huF _ using fun k' : {r : ℝ // 0 < r} =>
    finitePenalty_cauchy_exists hd .forward U hU_lip hU_nonneg hU_confined γ ε hγ hε A B k'
  choose uA huA huAuniq using fun k' : {r : ℝ // 0 < r} =>
    finitePenalty_cauchy_exists hd .adjoint U hU_lip hU_nonneg hU_confined γ ε hγ hε A B k'
  have hpen : ∀ k', GKEK.Internal.Capacity.IsKineticParabolicPenalty hd' U hU_lip
      hU_nonneg hUconf γ ε A B hAB k' (uF k') (uA k') := fun k' =>
    ⟨hγ, hε, fun T hT => ⟨(huF k').2.2.2.2.2.2.2 T hT, (huA k').2.2.2.2.2.2.2 T hT⟩⟩
  obtain ⟨_, _, _, _, _, _, hkStar, _, uStarRep, _, GStar, _, hcont, hae, _, hlim, _,
      hstation, hgrad, _⟩ :=
    GKEK.Internal.Capacity.kineticSoft hd' U hU_lip hU_nonneg hUconf γ ε hγ hε A B hAB
      f hf uF uA hpen
  have hsliceEq : ∀ t, 0 < t → ustarRep t = uStarRep k t := by
    intro t ht
    have hAE : ustarRep t =ᵐ[GKEK.gibbs U ε] uStarRep k t :=
      (hrep_slice t ht).trans (((huAuniq k) ustar hustar t ht.le).symm.trans
        (hae k t ht).2.symm)
    exact finitePenalty_eq_of_gibbs_ae U hU_lip ε
      (finitePenalty_continuous_slice ustarRep t ht hrep_cont)
      (finitePenalty_continuous_slice (uStarRep k) t ht (hcont k).2) hAE
  have hhstar : ∀ x, hstar x = (hkStar k).1 x := by
    intro x
    have hseq : ∀ᶠ t in atTop, uStarRep k t x = ustarRep t x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (congrFun (hsliceEq t ht) x).symm
    exact tendsto_nhds_unique (hstar_limit x) ((hlim k x).2.2.2.congr' hseq)
  have hfun : hstar = ⇑(hkStar k).1 := funext hhstar
  subst hfun
  exact ⟨fun x => (hkStar k).2 x, ⟨GStar k, (hgrad k).2.2.1, (hgrad k).2.2.2⟩,
    (hstation k).2⟩

end GKEK.Internal.Wells
