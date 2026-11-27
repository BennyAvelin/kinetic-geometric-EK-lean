/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! # Boundary equilibrium measures (equation (eq:ek-sources))

The four boundary measures of Lemma (ca:lem:kinetic-weak-capacity) are the sources of the selected
forward and adjoint equilibrium potentials of equation (eq:potential-selection). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction Manifold

namespace GKEK.Internal.Assembly

/-! ### Uniqueness of boundary-carried measures

The following three lemmas are adapted from the private lemmas `kwcul_ext_of_smooth`,
`kwcul_lifting`, `kwcul_first_unique` and `kwcul_pair_unique` of
`GeometricKineticEK/Helper/Capacity/CaLemKineticWeakCapacityUniqueMeasureLimits.lean`. -/

/-- Smooth bounded functions form a star subalgebra of bounded continuous functions. -/
private def eksSmoothBounded (d : ℕ) : StarSubalgebra ℝ (GKEK.Phase d →ᵇ ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ)}
  mul_mem' := fun {f g} (hf : ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ))
      (hg : ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)) =>
    show ContDiff ℝ ∞ (fun x => f x * g x) from hf.mul hg
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ))
      (hg : ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)) =>
    show ContDiff ℝ ∞ (fun x => f x + g x) from hf.add hg
  algebraMap_mem' := fun r => show ContDiff ℝ ∞ (fun _ : GKEK.Phase d => r) from contDiff_const
  star_mem' := fun {_} hf => hf

/-- A Gaussian centred at `x`, as a bounded continuous function. -/
private noncomputable def eksGaussian {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => Real.exp (-‖z - x‖ ^ 2))
    (by fun_prop) 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [sq_nonneg ‖z - x‖])

private theorem eksGaussian_apply {d : ℕ} (x z : GKEK.Phase d) :
    eksGaussian x z = Real.exp (-‖z - x‖ ^ 2) := rfl

private theorem eksGaussian_contDiff {d : ℕ} (x : GKEK.Phase d) :
    ContDiff ℝ ∞ (eksGaussian x : GKEK.Phase d → ℝ) := by
  have h : ContDiff ℝ ∞ (fun z : GKEK.Phase d => -‖z - x‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg
  exact Real.contDiff_exp.comp h

/-- Two finite measures on phase space that agree on smooth bounded functions are equal. -/
private theorem eks_ext_of_smooth {d : ℕ} {P P' : Measure (GKEK.Phase d)} [IsFiniteMeasure P]
    [IsFiniteMeasure P']
    (heq : ∀ g : GKEK.Phase d →ᵇ ℝ, ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ) →
      ∫ x, g x ∂P = ∫ x, g x ∂P') : P = P' := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (𝕜 := ℝ) (A := eksSmoothBounded d) ?_ (fun g hg => heq g hg)
  intro x y hxy
  refine ⟨_, ⟨(eksGaussian x).toContinuousMap, ⟨eksGaussian x, ?_, rfl⟩, rfl⟩, ?_⟩
  · exact eksGaussian_contDiff x
  · change eksGaussian x x ≠ eksGaussian x y
    rw [eksGaussian_apply, eksGaussian_apply]
    intro h
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
    have h' := Real.exp_injective h
    simp only [sub_self, norm_zero] at h'
    nlinarith [sq_pos_of_pos hpos]

/-- The smooth boundary lifting for a compact set `A` and a disjoint closed set `B`. -/
private theorem eks_lifting {d : ℕ} (A B : Set (GKEK.Phase d)) (hA : IsCompact A)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : GKEK.Phase d → ℝ, GKEK.Internal.Capacity.IsKineticBoundaryLifting A B f := by
  have hABc : A ⊆ Bᶜ := fun x hxA hxB => (Set.disjoint_left.mp hAB) hxA hxB
  obtain ⟨L, hLcompact, hLclosed, hAL, hLBc⟩ :=
    exists_compact_closed_between hA hB.isOpen_compl hABc
  obtain ⟨g, hgOne, hgZero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, GKEK.Phase d)) (M := GKEK.Phase d)
      (n := (⊤ : ℕ∞)) hA.isClosed hAL
  let f : GKEK.Phase d → ℝ := g
  have hfContDiff : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)
    exact ContMDiff.contDiff g.contMDiff
  have hfSupport : Function.support f ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (by simpa [f] using hgZero x hxL)
  have hfCompact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hLcompact hfSupport
  have hgOne' : {x | f x = 1} ∈ nhdsSet A := by
    change {x | g x = 1} ∈ nhdsSet A
    exact hgOne
  have hAneighborhood : A ⊆ interior {x | f x = 1} := by
    intro x hxA
    rw [mem_interior_iff_mem_nhds]
    exact (mem_nhdsSet_iff_forall.mp hgOne') x hxA
  have hdisj : Disjoint (interior {x | f x = 1}) Lᶜ := by
    apply Set.disjoint_left.mpr
    intro x hxOA hxOB
    have hone : f x = 1 := interior_subset hxOA
    have hzero : f x = 0 := by simpa [f] using hgZero x hxOB
    linarith
  exact ⟨f, ⟨hfContDiff, hfCompact⟩, interior {x | f x = 1}, Lᶜ, isOpen_interior,
    hLclosed.isOpen_compl, hAneighborhood, fun x hxB hxL => hLBc hxL hxB, hdisj,
    fun x hx => interior_subset hx, fun x hx => hgZero x hx⟩

/-- Uniqueness of the `A`-component from the signed identity: a smooth separator isolates `A`. -/
private theorem eks_first_unique {d : ℕ} (A B : Set (GKEK.Phase d)) (hA : IsCompact A)
    (hB : IsClosed B) (hAB : Disjoint A B) (μA μB μA' μB' : Measure (GKEK.Phase d))
    [IsFiniteMeasure μA] [IsFiniteMeasure μA'] (hμA : μA Aᶜ = 0) (hμA' : μA' Aᶜ = 0)
    (hμB : μB Bᶜ = 0) (hμB' : μB' Bᶜ = 0)
    (hsame : ∀ φ, GKEK.IsPhaseTest φ →
      ∫ x, φ x ∂μA - ∫ x, φ x ∂μB = ∫ x, φ x ∂μA' - ∫ x, φ x ∂μB') : μA = μA' := by
  obtain ⟨χ, hχ, OA, OB, -, -, hAOA, hBOB, -, hχA, hχB⟩ := eks_lifting A B hA hB hAB
  refine eks_ext_of_smooth fun g hg => ?_
  have hφ : GKEK.IsPhaseTest (fun x => g x * χ x) := ⟨hg.mul hχ.1, hχ.2.mul_left⟩
  have hAae : ∀ (ν : Measure (GKEK.Phase d)), ν Aᶜ = 0 → ∀ᵐ x ∂ν, x ∈ A := by
    intro ν hν
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with x hx using by simpa using hx
  have hBae : ∀ (ν : Measure (GKEK.Phase d)), ν Bᶜ = 0 → ∫ x, g x * χ x ∂ν = 0 := by
    intro ν hν
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with x hx
    have : x ∈ B := by simpa using hx
    simp [hχB x (hBOB this)]
  have hAeq : ∀ (ν : Measure (GKEK.Phase d)), ν Aᶜ = 0 →
      ∫ x, g x * χ x ∂ν = ∫ x, g x ∂ν := by
    intro ν hν
    refine integral_congr_ae ?_
    filter_upwards [hAae ν hν] with x hx
    simp [hχA x (hAOA hx)]
  have := hsame _ hφ
  rw [hBae μB hμB, hBae μB' hμB', hAeq μA hμA, hAeq μA' hμA'] at this
  simpa using this

/-- Both components of a signed measure identity are unique when they are carried by disjoint
compact sets. -/
private theorem eks_pair_unique {d : ℕ} (A B : Set (GKEK.Phase d)) (hA : IsCompact A)
    (hB : IsCompact B) (hAB : Disjoint A B) (μA μB μA' μB' : Measure (GKEK.Phase d))
    [IsFiniteMeasure μA] [IsFiniteMeasure μB] [IsFiniteMeasure μA'] [IsFiniteMeasure μB']
    (hμA : μA Aᶜ = 0) (hμB : μB Bᶜ = 0) (hμA' : μA' Aᶜ = 0) (hμB' : μB' Bᶜ = 0)
    (hsame : ∀ φ, GKEK.IsPhaseTest φ →
      ∫ x, φ x ∂μA - ∫ x, φ x ∂μB = ∫ x, φ x ∂μA' - ∫ x, φ x ∂μB') :
    μA = μA' ∧ μB = μB' :=
  ⟨eks_first_unique A B hA hB.isClosed hAB μA μB μA' μB' hμA hμA' hμB hμB' hsame,
    eks_first_unique B A hB hA.isClosed hAB.symm μB μA μB' μA' hμB hμB' hμA hμA'
      (fun φ hφ => by linarith [hsame φ hφ])⟩

/-- A smooth compactly supported phase test is a `C²` compactly supported phase test. -/
private theorem eks_c2 {d : ℕ} {φ : GKEK.Phase d → ℝ} (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsPhaseC2Test φ :=
  ⟨hφ.1.of_le (WithTop.coe_le_coe.mpr le_top), hφ.2⟩

/-! ### Closure facts about the terminals -/

private theorem eks_isCompact {d : ℕ} {D : Set (GKEK.Phase d)}
    (hD : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D) : IsCompact D := by
  obtain ⟨Ω, hΩ, hDeq⟩ := hD
  rw [hDeq]
  exact hΩ.1.isCompact_closure

private theorem eks_frontier_compact {d : ℕ} {D : Set (GKEK.Phase d)}
    (hD : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D) :
    IsCompact (frontier D) :=
  (eks_isCompact hD).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (eks_isCompact hD).isClosed.closure_eq.le)

private theorem eks_frontier_subset {d : ℕ} {D : Set (GKEK.Phase d)}
    (hD : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D) :
    frontier D ⊆ D :=
  frontier_subset_closure.trans (eks_isCompact hD).isClosed.closure_eq.le

/-- Equation (eq:ek-sources). For bounded Lipschitz terminal closures `A`, `B` that are disjoint,
contain centered balls and lie in their wells, there are four finite boundary-carried measures such
that the selected forward potential solves `-ρ_ε ℒ_ε h_ε = μ_A - μ_B` in weighted phase
distributions, and the selected adjoint potential solves `-ρ_ε ℒ_ε^* h*_ε = η_A - η_B`
(`IsAdjointBoundarySource`, which also records the a.e. vanishing on `B` and the uniqueness of the
adjoint boundary measures). The proof applies Lemma (ca:lem:kinetic-weak-capacity) for the measures
and pairings, identifies its hard limits with the selected potentials by the capacity identification
step in the proof of equation (eq:potential-selection), and obtains the `B`-a.e. condition from the
terminal boundaries null step in the proof of Lemma (ca:lem:kinetic-soft). -/
theorem ekSources {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hqaMin : IsLocalMin U qa) (hqbMin : IsLocalMin U qb) (hqab : qa ≠ qb)
    (hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set
    (GKEK.Phase d)) (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A)
    (hB : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B) (hAB : Disjoint A B)
    (hAwell : A ⊆ GKEK.well U lam (GKEK.Phase.mk qa 0)) (hBwell : B ⊆ GKEK.well U lam
    (GKEK.Phase.mk qb 0)) (hAball : ∃ r > 0, Metric.ball (GKEK.Phase.mk qa 0) r ⊆ A)
    (hBball : ∃ r > 0, Metric.ball (GKEK.Phase.mk qb 0) r ⊆ B) : ∃ μA μB ηA ηB : Measure
    (GKEK.Phase d), IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧
    IsFiniteMeasure ηB ∧ μA ((frontier A)ᶜ) = 0 ∧ μB ((frontier B)ᶜ) = 0 ∧ ηA
    ((frontier A)ᶜ) = 0 ∧ ηB ((frontier B)ᶜ) = 0 ∧ (∀ φ, GKEK.IsPhaseTest φ →
    GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
    (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ = (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
    GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
    (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
    (∀ ηA' ηB', IsFiniteMeasure ηA' → IsFiniteMeasure ηB' → ηA' ((frontier A)ᶜ) = 0 → ηB'
    ((frontier B)ᶜ) = 0 → (∀ φ, GKEK.IsPhaseTest φ →
    GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
    (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
    (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') → ηA' = ηA ∧ ηB' = ηB) := by
  classical
  have _hlevel := hlevel
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf' : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC⟩ := hUconf
    exact ⟨c, hc, max C 0, le_max_right _ _, fun q => by linarith [hC q, le_max_left C 0]⟩
  have hUconf'' : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC0, hC⟩ := hUconf'
    exact ⟨c, C, hc, hC0, hC⟩
  obtain ⟨rA, hrA, hAball'⟩ := hAball
  obtain ⟨rB, hrB, hBball'⟩ := hBball
  obtain ⟨hk, hkStar, Gk, GStarK, hstat, -, -, -, -, -, -, ⟨u, uStar, -, -, -,
    ⟨h, hStar, ARef, BRef, -, -, hkRef, hRef, uRef, -, -, -, -, -, -, -, hpoint, -, -, -, -,
      -, -, -, hBstar, -, ⟨μA, μB, ηA, ηB, hfμA, hfμB, hfηA, hfηB, -, -, -, -, -, -, -, -,
        hμAfr, hμBfr, hηAfr, hηBfr, hfwd, hadj, -, -, -, -⟩⟩⟩⟩ :=
    GKEK.Internal.Capacity.kineticWeakCapacity hd1 U hUlip hUnonneg hUconf' γ ε hγ hε
      ⟨A, hA⟩ ⟨B, hB⟩ hAB
  have hselF : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h :=
    funext (GKEK.Internal.Wells.potentialSelectionCapacityIdentification hd U hUlip hUnonneg
      hUconf'' qa qb hqaMin hqbMin hqab hminima γ ε lam rA rB hγ hε hrA hrB ⟨A, hA⟩ ⟨B, hB⟩ hAB
      hAball' hBball' hAwell hBwell .forward hk h (fun k => (hstat k).1) (fun x => (hpoint x).1))
  have hselA : GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B = hStar :=
    funext (GKEK.Internal.Wells.potentialSelectionCapacityIdentification hd U hUlip hUnonneg
      hUconf'' qa qb hqaMin hqbMin hqab hminima γ ε lam rA rB hγ hε hrA hrB ⟨A, hA⟩ ⟨B, hB⟩ hAB
      hAball' hBball' hAwell hBwell .adjoint hkStar hStar (fun k => (hstat k).2)
      (fun x => (hpoint x).2)).1
  obtain ⟨-, -, hgA, hgB, -⟩ := GKEK.Internal.Capacity.kineticSoftTerminalBoundariesNull hd1 U
    hUlip hUnonneg hUconf' γ ε hγ hε A B hA hB
  have hBae : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → hStar x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hgB] with x hx hxB
    refine hBstar x ?_
    by_contra hxi
    exact hx ⟨subset_closure hxB, hxi⟩
  have hcA : IsCompact (frontier A) := eks_frontier_compact hA
  have hcB : IsCompact (frontier B) := eks_frontier_compact hB
  have hdisj : Disjoint (frontier A) (frontier B) :=
    hAB.mono (eks_frontier_subset hA) (eks_frontier_subset hB)
  have hadj' : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        (∫ x, φ x ∂ηA) - ∫ x, φ x ∂ηB := fun φ hφ =>
    hadj φ (eks_c2 hφ)
  have huniq : ∀ ηA' ηB' : Measure (GKEK.Phase d), IsFiniteMeasure ηA' → IsFiniteMeasure ηB' →
      ηA' ((frontier A)ᶜ) = 0 → ηB' ((frontier B)ᶜ) = 0 →
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
          (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') → ηA' = ηA ∧ ηB' = ηB := by
    intro ηA' ηB' hfA' hfB' hA' hB' hpair
    obtain ⟨h1, h2⟩ := eks_pair_unique (frontier A) (frontier B) hcA hcB hdisj ηA ηB ηA' ηB'
      hηAfr hηBfr hA' hB' (fun φ hφ => by rw [← hadj' φ hφ, ← hpair φ hφ])
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨μA, μB, ηA, ηB, hfμA, hfμB, hfηA, hfηB, hμAfr, hμBfr, hηAfr, hηBfr, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [hselF]
    exact hfwd φ (eks_c2 hφ)
  · rw [hselA]
    exact ⟨hfηA, hfηB, hηAfr, hηBfr, hBae, hadj', huniq⟩
  · rw [hselA]
    exact huniq

end GKEK.Internal.Assembly

end
