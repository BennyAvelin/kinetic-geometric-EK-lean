/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPotentialSelection
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamilyIdentification

/-! # Identification of the selected potentials with the capacity producer family -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Two continuous functions that agree Gibbs-a.e. agree everywhere. The argument is the one
used by the private lemma `potentialSelection_eq_of_gibbs_ae` of `EqPotentialSelection`: the
Gibbs measure has a positive density with respect to Lebesgue measure, and Lebesgue measure has
full support. -/
private theorem capIdent_eq_of_gibbs_ae {d : ℕ}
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

/-- A function continuous on `(0,∞) × phase space` is continuous on every positive-time slice. -/
private theorem capIdent_continuous_slice {d : ℕ} (F : ℝ × GKEK.Phase d → ℝ)
    (hF : ContinuousOn F (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (t : ℝ) (ht : 0 < t) : Continuous (fun x : GKEK.Phase d => F (t, x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hpoint : ContinuousAt F (t, x) :=
    hF.continuousAt (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨ht, Set.mem_univ x⟩)
  exact hpoint.comp (continuousAt_const.prodMk continuousAt_id)

/-- The finite-rate limits of two continuous evolution families agree at every point when the
families agree Gibbs-a.e. at every positive time. -/
private theorem capIdent_rate_limit_eq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ)
    (vRep w : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ)
    (hfin hsel : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ)
    (hvCont : ∀ k, ContinuousOn (fun z : ℝ × GKEK.Phase d => vRep k z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hwCont : ∀ k, ContinuousOn (Function.uncurry (w k))
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hae : ∀ k t, 0 < t → vRep k t =ᵐ[GKEK.gibbs U ε] w k t)
    (hvLim : ∀ k x, Tendsto (fun t => vRep k t x) atTop (𝓝 (hfin k x)))
    (hwLim : ∀ k x, Tendsto (fun t => w k t x) atTop (𝓝 (hsel k x))) :
    ∀ k x, hfin k x = hsel k x := by
  intro k x
  have hslice : ∀ t, 0 < t → vRep k t x = w k t x := by
    intro t ht
    have hv := capIdent_continuous_slice _ (hvCont k) t ht
    have hw := capIdent_continuous_slice _ (hwCont k) t ht
    exact congrFun (capIdent_eq_of_gibbs_ae U hUlip ε hv hw (hae k t ht)) x
  have heventually : ∀ᶠ t in atTop, vRep k t x = w k t x := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht using hslice t ht
  exact tendsto_nhds_unique ((hvLim k x).congr' heventually) (hwLim k x)

/-- The limit over the penalty rate of two pointwise-equal finite-rate families agree. -/
private theorem capIdent_hard_limit_eq {d : ℕ}
    (hfin hsel : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ) (hInf hS : GKEK.Phase d → ℝ)
    (hfinEq : ∀ k x, hfin k x = hsel k x)
    (h₁ : ∀ x, Tendsto (fun k => hfin k x) atTop (𝓝 (hInf x)))
    (h₂ : ∀ x, Tendsto (fun k => hsel k x) atTop (𝓝 (hS x))) :
    ∀ x, hInf x = hS x := by
  intro x
  have heventually : ∀ᶠ k in atTop, hfin k x = hsel k x :=
    Filter.Eventually.of_forall fun k => hfinEq k x
  exact tendsto_nhds_unique ((h₁ x).congr' heventually) (h₂ x)

private theorem capIdent_closed {d : ℕ}
    (A : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) :
    IsClosed A.1 := by
  rcases A.2 with ⟨Ω, _, hAeq⟩
  rw [hAeq]
  exact isClosed_closure

private theorem capIdent_indicator_bound {d : ℕ} (S : Set (GKEK.Phase d))
    (c : ℝ) (hc : 0 ≤ c) (x : GKEK.Phase d) :
    ‖c * S.indicator (fun _ => (1 : ℝ)) x‖ ≤ c := by
  by_cases hx : x ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, abs_of_nonneg hc, hc]

/-- The finite-strip solutions of the selected family are whole-space Cauchy solutions in the
sense of `kineticCauchySolution`: the zero datum, the bounded measurable indicator source on the
terminal set, and the bounded nonnegative absorption on the open terminal interiors. -/
private theorem capIdent_cauchySolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ : ℝ) (hγ : 0 < γ) (ε : ℝ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (k : {r : ℝ // 0 < r}) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : ∀ T, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u) :
    kineticCauchySolution direction U hU_lip hU_nonneg hU_confined γ hγ ε hε
      (fun _ => 0) (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x) u := by
  have hAm : MeasurableSet A.1 := (capIdent_closed A).measurableSet
  have hOm : MeasurableSet (interior A.1 ∪ interior B.1) :=
    (isOpen_interior.union isOpen_interior).measurableSet
  have hgm : Measurable (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2) :=
    ((measurable_const.indicator hAm).const_mul k.1).comp measurable_snd
  have hκm : Measurable (fun x : GKEK.Phase d =>
      k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) :=
    (measurable_const.indicator hOm).const_mul k.1
  refine ⟨measurable_const.comp measurable_subtype_coe, hκm.comp measurable_subtype_coe,
    hgm.comp measurable_subtype_coe, ?_, ?_, ?_, ?_, hu⟩
  · exact memLp_top_of_bound aestronglyMeasurable_const 0
      (Filter.Eventually.of_forall fun _ => by simp)
  · refine memLp_top_of_bound hκm.aestronglyMeasurable k.1 (Filter.Eventually.of_forall ?_)
    intro x
    exact capIdent_indicator_bound _ k.1 k.2.le x
  · refine memLp_top_of_bound hgm.aestronglyMeasurable k.1 (Filter.Eventually.of_forall ?_)
    intro z
    exact capIdent_indicator_bound A.1 k.1 k.2.le z.2
  · refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simp [Set.indicator_of_mem hx, k.2.le]
    · simp [Set.indicator_of_notMem hx]

/-- The capacity identification step in the proof of equation (eq:potential-selection); sources:,
Appendix A. The named selected forward, adjoint and finite-penalty adjoint potentials of equation
(eq:potential-selection) agree with the supplied stationary penalty family and its pointwise hard
limit, in the supplied direction. The proof applies equation (eq:potential-selection) to the matched
evolutions of the selected family step in the proof of Lemma (ca:lem:kinetic-weak-capacity),
identifies the evolution limits with the selected stationary family, and then applies the selected
family identification step in the proof of Lemma (ca:lem:kinetic-weak-capacity). -/
theorem potentialSelectionCapacityIdentification {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hqa_min : IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b)
    (hqab : q_a ≠ q_b) (hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε lam r_a r_b : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hra : 0 < r_a) (hrb : 0 < r_b)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (direction : GKEK.KineticOperatorDirection)
    (hk : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (h : GKEK.Phase d → ℝ)
    (hstationary : ∀ k, GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε (hk k).1
      (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk k).1 x))
    (hpoint : ∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x))) :
    match direction with
    | .forward => ∀ x, GKEK.Internal.Wells.selectedForwardPotential U γ ε A.1 B.1 x = h x
    | .adjoint =>
      (∀ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x = h x) ∧
        ∀ k : {r : ℝ // 0 < r}, ∀ x,
          GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x = (hk k).1 x := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨_, _, _, hkS, hkStarS, _, _, u, uStar, hS, hStarS, hcauchy, hcont, hstat, _, htime,
    _, hpt, _, _, _, _, _, _⟩ := GKEK.Internal.Capacity.kineticSelectedFamily hd' U hU_lip
      hU_nonneg hUconf γ ε hγ hε A B hAB
  have hustar : ∀ k, kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined γ hγ ε hε
      (fun _ => 0) (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x)
      (uStar k) := fun k =>
    capIdent_cauchySolution .adjoint U hU_lip hU_nonneg hU_confined γ hγ ε hε A B k (uStar k)
      (fun T hT => (hcauchy k T hT).2)
  have hu : ∀ k, kineticCauchySolution .forward U hU_lip hU_nonneg hU_confined γ hγ ε hε
      (fun _ => 0) (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x)
      (u k) := fun k =>
    capIdent_cauchySolution .forward U hU_lip hU_nonneg hU_confined γ hγ ε hε A B k (u k)
      (fun T hT => (hcauchy k T hT).1)
  obtain ⟨ustarRep, uRep, hstar, h', hStarInf, hInf, hStarRep, hRep, hTimeStar, hTime, _, _,
    hPenalty, _, _, _, _, _, _, _, hSelF, hSelA, hSelP⟩ :=
    potential_selection hd U hU_lip hU_nonneg hU_confined q_a q_b hqa_min hqb_min hqab
      hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball hA_well hB_well
      uStar u hustar hu
  have hfinF : ∀ k x, h' k x = (hkS k).1 x :=
    capIdent_rate_limit_eq U hU_lip ε uRep u h' (fun k x => (hkS k).1 x)
      (fun k => (hRep k).1) (fun k => (hcont k).1) (fun k t ht => (hRep k).2.1 t ht)
      (fun k x => (hTime k x).2) (fun k x => (htime k x).1)
  have hfinA : ∀ k x, hstar k x = (hkStarS k).1 x :=
    capIdent_rate_limit_eq U hU_lip ε ustarRep uStar hstar (fun k x => (hkStarS k).1 x)
      (fun k => (hStarRep k).1) (fun k => (hcont k).2) (fun k t ht => (hStarRep k).2.1 t ht)
      (fun k x => (hTimeStar k x).2) (fun k x => (htime k x).2)
  have hhardF : ∀ x, hInf x = hS x :=
    capIdent_hard_limit_eq h' (fun k x => (hkS k).1 x) hInf hS hfinF
      (fun x => (hPenalty x).2) (fun x => (hpt x).1)
  have hhardA : ∀ x, hStarInf x = hStarS x :=
    capIdent_hard_limit_eq hstar (fun k x => (hkStarS k).1 x) hStarInf hStarS hfinA
      (fun x => (hPenalty x).1) (fun x => (hpt x).2)
  cases direction with
  | forward =>
    obtain ⟨_, hhEq⟩ := GKEK.Internal.Capacity.kineticSelectedFamilyPointwiseIdentification
      hd' U hU_lip hU_nonneg hUconf γ ε hγ hε A B hAB .forward hk hkS h hS hstationary
      (fun k => (hstat k).1) hpoint (fun x => (hpt x).1)
    intro x
    rw [hSelF x, hhardF x, hhEq x]
  | adjoint =>
    obtain ⟨hkEq, hhEq⟩ := GKEK.Internal.Capacity.kineticSelectedFamilyPointwiseIdentification
      hd' U hU_lip hU_nonneg hUconf γ ε hγ hε A B hAB .adjoint hk hkStarS h hStarS hstationary
      (fun k => (hstat k).2) hpoint (fun x => (hpt x).2)
    refine ⟨fun x => ?_, fun k x => ?_⟩
    · rw [hSelA x, hhardA x, hhEq x]
    · rw [hSelP k x, hfinA k x, hkEq k x]

end GKEK.Internal.Wells

end
