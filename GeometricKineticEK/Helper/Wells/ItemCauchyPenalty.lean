/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqPotentialSelection
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoft
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy

/-! # Selected adjoint representatives and the penalty limit -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- A pointwise limit of values in `[0,1]` lies in `[0,1]`. -/
private theorem cauchyPenalty_limit_mem_Icc {ι α : Type*} {l : Filter ι} [l.NeBot]
    (g : ι → α → ℝ) (F : α → ℝ) (hg : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1)
    (hlim : ∀ x, Tendsto (fun k => g k x) l (𝓝 (F x))) (x : α) :
    0 ≤ F x ∧ F x ≤ 1 :=
  ⟨ge_of_tendsto' (hlim x) fun k => (hg k x).1, le_of_tendsto' (hlim x) fun k => (hg k x).2⟩

/-- Convergence of the squared `L²` integrals of memberships in `L²` gives convergence of the
`L²` seminorms. -/
private theorem cauchyPenalty_eLpNorm_tendsto {ι α : Type*} [MeasurableSpace α] {l : Filter ι}
    {μ : Measure α} (r : ι → α → ℝ) (hmem : ∀ k, MemLp (r k) 2 μ)
    (hlim : Tendsto (fun k => ∫ x, (r k x) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun k => eLpNorm (r k) 2 μ) l (𝓝 0) := by
  have hform : ∀ k, eLpNorm (r k) 2 μ =
      ENNReal.ofReal ((∫ x, (r k x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) := by
    intro k
    rw [(hmem k).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    norm_num
  simp_rw [hform]
  have hrpow : ContinuousAt (fun s : ℝ => s ^ (1 / 2 : ℝ)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have h1 : Tendsto (fun k => (∫ x, (r k x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    have h := hrpow.tendsto.comp hlim
    rwa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
  rwa [ENNReal.ofReal_zero] at h2

/-- Item (item:cauchy-penalty). The penalized adjoint potentials `h*_{k,ε}` selected in equation
(eq:potential-selection) are continuous with values in `[0,1]`, have a Gibbs-`L²` weak momentum
gradient and solve the finite-penalty equation weakly (equation (eq:finite-penalty-equation)); they
converge pointwise and in `L²(μ_ε)` to the selected hard potential `h*_ε ∈ [0,1]`.

Proof: the selected family step in the proof of Lemma (ca:lem:kinetic-weak-capacity) supplies the
stationary family `hkStar`, its gradients, its equation and both limits, together with `h*_ε`; the
capacity identification of equation (eq:potential-selection) shows that the named potentials are
that family and its pointwise limit. The `L²` statement passes from squared integrals to `eLpNorm`
using that the family is bounded and the Gibbs measure is finite. -/
theorem cauchy_penalty_selected_equilibria {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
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
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    (∀ k : {k : ℝ // 0 < k},
      Continuous (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1) ∧
      ∀ x, 0 ≤ GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x ∧
        GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x ≤ 1) ∧
    (∀ x, 0 ≤ GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∧
      GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ≤ 1) ∧
    (∀ k : {k : ℝ // 0 < k}, ∃ Gstar : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1) Gstar ∧
      MemLp Gstar (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε
        (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1)
        (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          (k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) *
            GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x)) ∧
    (∀ x, Filter.Tendsto (fun k : {k : ℝ // 0 < k} =>
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x) Filter.atTop
      (𝓝 (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x))) ∧
    Filter.Tendsto (fun k : {k : ℝ // 0 < k} =>
      eLpNorm (fun x => GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x -
        GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x) 2 (GKEK.gibbs U ε))
      Filter.atTop (𝓝 0) := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨_, _, _, _, hkStar, _, GStarK, _, _, _, hStar, _, _, hstat, hgrad, _, _, hpt, _, hL2Star,
    _, hmemhStar, _, _⟩ := GKEK.Internal.Capacity.kineticSelectedFamily hd' U hU_lip hU_nonneg
      hUconf γ ε hγ hε A B hAB
  have hid : (∀ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x = hStar x) ∧
      ∀ k : {r : ℝ // 0 < r}, ∀ x,
        GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x = (hkStar k).1 x :=
    potentialSelectionCapacityIdentification hd U hU_lip hU_nonneg hU_confined q_a q_b hqa_min
      hqb_min hqab hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball hA_well hB_well
      .adjoint hkStar hStar (fun k => (hstat k).2) (fun x => (hpt x).2)
  have hpen : ∀ k : {r : ℝ // 0 < r},
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 = ⇑(hkStar k).1 :=
    fun k => funext (hid.2 k)
  have hsel : GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 = hStar :=
    funext hid.1
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hU_lip ⟨c, C, hc, hC, hconf⟩
  have hlim := cauchyPenalty_limit_mem_Icc (l := Filter.atTop) (fun k x => (hkStar k).1 x) hStar
    (fun k x => (hkStar k).2 x) (fun x => (hpt x).2)
  simp only [hpen, hsel]
  refine ⟨fun k => ⟨(hkStar k).1.continuous, (hkStar k).2⟩, hlim, fun k => ?_,
    fun x => (hpt x).2, ?_⟩
  · exact ⟨GStarK k, (hgrad k).2.2.1, (hgrad k).2.2.2, (hstat k).2⟩
  · refine cauchyPenalty_eLpNorm_tendsto (fun k x => (hkStar k).1 x - hStar x) (fun k => ?_) hL2Star
    refine MemLp.sub (MemLp.of_bound (hkStar k).1.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)) hmemhStar
    have := (hkStar k).2 x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]

end GKEK.Internal.Wells
