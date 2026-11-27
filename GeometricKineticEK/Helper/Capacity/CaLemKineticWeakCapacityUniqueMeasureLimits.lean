/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityMeasureSubsequences
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! # Uniqueness of the finite-penalty measure limits

The unique measure limits step in the proof of Lemma (ca:lem:kinetic-weak-capacity) (for the
statement). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction Manifold

namespace GKEK.Internal.Capacity

/-- Smooth bounded functions form a star subalgebra of bounded continuous functions. -/
private def kwculSmoothBounded (d : ℕ) : StarSubalgebra ℝ (GKEK.Phase d →ᵇ ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ)}
  mul_mem' := fun {f g} (hf : ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ))
      (hg : ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)) =>
    show ContDiff ℝ ∞ (fun x => f x * g x) from hf.mul hg
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ))
      (hg : ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ)) =>
    show ContDiff ℝ ∞ (fun x => f x + g x) from hf.add hg
  algebraMap_mem' := fun r => show ContDiff ℝ ∞ (fun _ : GKEK.Phase d => r) from contDiff_const
  star_mem' := fun {_} hf => hf

private theorem mem_kwculSmoothBounded {d : ℕ} (f : GKEK.Phase d →ᵇ ℝ) :
    f ∈ kwculSmoothBounded d ↔ ContDiff ℝ ∞ (f : GKEK.Phase d → ℝ) := Iff.rfl


/-- A Gaussian centred at `x`, as a bounded continuous function. -/
private noncomputable def kwculGaussian {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => Real.exp (-‖z - x‖ ^ 2))
    (by fun_prop) 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [sq_nonneg ‖z - x‖])

private theorem kwculGaussian_apply {d : ℕ} (x z : GKEK.Phase d) :
    kwculGaussian x z = Real.exp (-‖z - x‖ ^ 2) := rfl

private theorem kwculGaussian_contDiff {d : ℕ} (x : GKEK.Phase d) :
    ContDiff ℝ ∞ (kwculGaussian x : GKEK.Phase d → ℝ) := by
  have h : ContDiff ℝ ∞ (fun z : GKEK.Phase d => -‖z - x‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg
  exact Real.contDiff_exp.comp h

/-- Two finite measures on phase space that agree on smooth bounded functions are equal. -/
private theorem kwcul_ext_of_smooth {d : ℕ} {P P' : Measure (GKEK.Phase d)} [IsFiniteMeasure P]
    [IsFiniteMeasure P']
    (heq : ∀ g : GKEK.Phase d →ᵇ ℝ, ContDiff ℝ ∞ (g : GKEK.Phase d → ℝ) →
      ∫ x, g x ∂P = ∫ x, g x ∂P') : P = P' := by
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (𝕜 := ℝ) (A := kwculSmoothBounded d) ?_ (fun g hg => heq g hg)
  intro x y hxy
  refine ⟨_, ⟨(kwculGaussian x).toContinuousMap, ⟨kwculGaussian x, ?_, rfl⟩, rfl⟩, ?_⟩
  · exact kwculGaussian_contDiff x
  · change kwculGaussian x x ≠ kwculGaussian x y
    rw [kwculGaussian_apply, kwculGaussian_apply]
    intro h
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
    have h' := Real.exp_injective h
    simp only [sub_self, norm_zero] at h'
    nlinarith [sq_pos_of_pos hpos]

/-- The smooth boundary lifting of the smooth separation of disjoint compact sets for a compact set
`A` and a disjoint closed set `B`. (Adapted from the private `kineticSelectedFamilyLifting` in
`CaLemKineticSelectedFamily.lean`, without the `[0,1]` bound.) -/
private theorem kwcul_lifting {d : ℕ} (A B : Set (GKEK.Phase d)) (hA : IsCompact A)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : GKEK.Phase d → ℝ, IsKineticBoundaryLifting A B f := by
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
private theorem kwcul_first_unique {d : ℕ} (A B : Set (GKEK.Phase d)) (hA : IsCompact A)
    (hB : IsClosed B) (hAB : Disjoint A B) (μA μB μA' μB' : Measure (GKEK.Phase d))
    [IsFiniteMeasure μA] [IsFiniteMeasure μA'] (hμA : μA Aᶜ = 0) (hμA' : μA' Aᶜ = 0)
    (hμB : μB Bᶜ = 0) (hμB' : μB' Bᶜ = 0)
    (hsame : ∀ φ, GKEK.IsPhaseTest φ →
      ∫ x, φ x ∂μA - ∫ x, φ x ∂μB = ∫ x, φ x ∂μA' - ∫ x, φ x ∂μB') : μA = μA' := by
  obtain ⟨χ, hχ, OA, OB, -, -, hAOA, hBOB, -, hχA, hχB⟩ := kwcul_lifting A B hA hB hAB
  refine kwcul_ext_of_smooth fun g hg => ?_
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
compact sets: the signed identity for two quadruples forces equality of the components. -/
private theorem kwcul_pair_unique {d : ℕ} (A B : Set (GKEK.Phase d)) (hA : IsCompact A)
    (hB : IsCompact B) (hAB : Disjoint A B) (μA μB μA' μB' : Measure (GKEK.Phase d))
    [IsFiniteMeasure μA] [IsFiniteMeasure μB] [IsFiniteMeasure μA'] [IsFiniteMeasure μB']
    (hμA : μA Aᶜ = 0) (hμB : μB Bᶜ = 0) (hμA' : μA' Aᶜ = 0) (hμB' : μB' Bᶜ = 0)
    (hsame : ∀ φ, GKEK.IsPhaseTest φ →
      ∫ x, φ x ∂μA - ∫ x, φ x ∂μB = ∫ x, φ x ∂μA' - ∫ x, φ x ∂μB') :
    μA = μA' ∧ μB = μB' :=
  ⟨kwcul_first_unique A B hA hB.isClosed hAB μA μB μA' μB' hμA hμA' hμB hμB' hsame,
    kwcul_first_unique B A hB hA.isClosed hAB.symm μB μA μB' μA' hμB hμB' hμA hμA'
      (fun φ hφ => by linarith [hsame φ hφ])⟩

private theorem kwcul_compact {d : ℕ}
    (D : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D}) : IsCompact D.1 := by
  obtain ⟨Ω, hΩ, hD⟩ := D.2
  rw [hD]
  exact hΩ.1.isCompact_closure

private theorem kwcul_tendsto_of_subseq {F : {r : ℝ // 0 < r} → ℝ} {L : ℝ}
    (H : ∀ ns : ℕ → {r : ℝ // 0 < r}, Tendsto ns atTop atTop →
      ∃ κ : ℕ → ℕ, Tendsto (fun n => F (ns (κ n))) atTop (𝓝 L)) :
    Tendsto F atTop (𝓝 L) := by
  have hcg : (atTop : Filter (Set.Ioi (0 : ℝ))).IsCountablyGenerated := by
    rw [atTop_Ioi_eq (0 : ℝ)]
    exact Filter.comap.isCountablyGenerated _ _
  have hcg' : (atTop : Filter {r : ℝ // 0 < r}).IsCountablyGenerated := hcg
  exact tendsto_of_subseq_tendsto fun ns hns => H ns hns

/-- The unique measure limits step in the proof of Lemma (ca:lem:kinetic-weak-capacity) (for the
statement): the four finite-penalty soft measures converge along the whole filter `k → ∞` (not only
along subsequences) against continuous tests, to four finite measures carried by the closed
terminals `A`, `B`, `A`, `B`. The limits satisfy both signed Gibbs identities against compactly
supported smooth tests. Uniqueness comes from separating `A` from `B` with a smooth lifting in the
difference of two subsequential signed identities. -/
theorem kineticWeakCapacityUniqueMeasureLimits {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
    LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c *
    ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) //
    IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (hk hkStar : {r : ℝ // 0 < r} →
    {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}) (h hStar : GKEK.Phase d → ℝ) (hmem : MemLp
    h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (hpoint : ∀ x,
    Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x)) ∧ Tendsto (fun k => (hkStar k).1 x) atTop (𝓝
    (hStar x))) (hL2 : Tendsto (fun k => ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x, ((hkStar k).1 x - hStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (hstationary : ∀ k, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1 (fun
    x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x - k.1 * (interior A.1 ∪ interior B.1).indicator
    (fun _ => (1 : ℝ)) x * (hk k).1 x) ∧ GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U
    γ ε (hkStar k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x - k.1 * (interior A.1 ∪
    interior B.1).indicator (fun _ => (1 : ℝ)) x * (hkStar k).1 x)) (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀
    k, (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).1
    Set.univ ≤ ENNReal.ofReal C ∧ (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k
    (hk k) (hkStar k)).2.1 Set.univ ≤ ENNReal.ofReal C ∧ (kineticSoftMeasures hd U hUlip hU0
    hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.1 Set.univ ≤ ENNReal.ofReal C ∧
    (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.2
    Set.univ ≤ ENNReal.ofReal C) : ∃ μA μB ηA ηB : Measure (GKEK.Phase d), IsFiniteMeasure μA ∧
    IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧ μA A.1ᶜ = 0 ∧ μB B.1ᶜ = 0 ∧ ηA
    A.1ᶜ = 0 ∧ ηB B.1ᶜ = 0 ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun k => ∫ x, f x
    ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).1) atTop (𝓝
    (∫ x, f x ∂μA))) ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun k => ∫ x, f x
    ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.1) atTop
    (𝓝 (∫ x, f x ∂μB))) ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun k => ∫ x, f x
    ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.1)
    atTop (𝓝 (∫ x, f x ∂ηA))) ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun k => ∫ x, f
    x ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.2)
    atTop (𝓝 (∫ x, f x ∂ηB))) ∧ (∀ φ, GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing
    .forward Set.univ U γ ε h φ = ∫ x, φ x ∂μA - ∫ x, φ x ∂μB) ∧ ∀ φ, GKEK.IsPhaseTest φ →
    GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ = ∫ x, φ x ∂ηA - ∫ x, φ x
    ∂ηB := by
  classical
  have _hpointUnused := hpoint
  obtain ⟨C, hC0, hC⟩ := hbound
  have hAc : IsCompact A.1 := kwcul_compact A
  have hBc : IsCompact B.1 := kwcul_compact B
  -- the subsequence theorem, applied to an arbitrary sequence of rates tending to infinity
  have hsubseq : ∀ ns : ℕ → {r : ℝ // 0 < r}, Tendsto ns atTop atTop →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ μA μB ηA ηB : Measure (GKEK.Phase d),
        (IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB) ∧
        (μA A.1ᶜ = 0 ∧ μB B.1ᶜ = 0 ∧ ηA A.1ᶜ = 0 ∧ ηB B.1ᶜ = 0) ∧
        ((∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂(kineticSoftMeasures
          hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n)) (hk (ns (κ n)))
          (hkStar (ns (κ n)))).1) atTop (𝓝 (∫ x, f x ∂μA))) ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂(kineticSoftMeasures
          hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n)) (hk (ns (κ n)))
          (hkStar (ns (κ n)))).2.1) atTop (𝓝 (∫ x, f x ∂μB))) ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂(kineticSoftMeasures
          hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n)) (hk (ns (κ n)))
          (hkStar (ns (κ n)))).2.2.1) atTop (𝓝 (∫ x, f x ∂ηA))) ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂(kineticSoftMeasures
          hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n)) (hk (ns (κ n)))
          (hkStar (ns (κ n)))).2.2.2) atTop (𝓝 (∫ x, f x ∂ηB)))) ∧
        ((∀ φ, GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ
            = ∫ x, φ x ∂μA - ∫ x, φ x ∂μB) ∧
          ∀ φ, GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
            hStar φ = ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB) := by
    intro ns hns
    have hns' : Tendsto (fun n => (ns n).1) atTop atTop :=
      (tendsto_Ioi_atTop (a := (0 : ℝ)) (f := ns)).mp hns
    obtain ⟨κ, hκ, μA, μB, ηA, ηB, hfA, hfB, hfηA, hfηB, hsA, hsB, hsηA, hsηB, -, cA, cB, cηA,
      cηB, hfwd, hadj⟩ := kineticWeakCapacityMeasureSubsequences hd U hUlip hU0 hUconf ε γ hε hγ
      A B hAB ns hns' (fun n => hk (ns n)) (fun n => hkStar (ns n)) h hStar hmem
      ⟨hL2.1.comp hns, hL2.2.comp hns⟩ (fun n => hstationary (ns n)) _ _ _ _
      (fun n => ⟨rfl, rfl, rfl, rfl⟩) ⟨C, hC0, fun n => hC (ns n)⟩
    exact ⟨κ, hκ, μA, μB, ηA, ηB, ⟨hfA, hfB, hfηA, hfηB⟩, ⟨hsA, hsB, hsηA, hsηB⟩,
      ⟨cA, cB, cηA, cηB⟩, hfwd, hadj⟩
  -- one fixed limit, from the sequence of rates `n + 1`
  obtain ⟨κ₀, -, μA, μB, ηA, ηB, ⟨hfA, hfB, hfηA, hfηB⟩, ⟨hsA, hsB, hsηA, hsηB⟩, -, hfwd, hadj⟩ :=
    hsubseq (fun n : ℕ => ⟨(n : ℝ) + 1, by positivity⟩) (by
      refine (tendsto_Ioi_atTop (a := (0 : ℝ))).mpr ?_
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  -- every subsequential limit is this limit, hence the full family converges
  have hsame : ∀ ns : ℕ → {r : ℝ // 0 < r}, Tendsto ns atTop atTop →
      ∃ κ : ℕ → ℕ, (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x
          ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n))
          (hk (ns (κ n))) (hkStar (ns (κ n)))).1) atTop (𝓝 (∫ x, f x ∂μA))) ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x
          ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n))
          (hk (ns (κ n))) (hkStar (ns (κ n)))).2.1) atTop (𝓝 (∫ x, f x ∂μB))) ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x
          ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n))
          (hk (ns (κ n))) (hkStar (ns (κ n)))).2.2.1) atTop (𝓝 (∫ x, f x ∂ηA))) ∧
        (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x
          ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (ns (κ n))
          (hk (ns (κ n))) (hkStar (ns (κ n)))).2.2.2) atTop (𝓝 (∫ x, f x ∂ηB))) := by
    intro ns hns
    obtain ⟨κ, -, μA', μB', ηA', ηB', ⟨hfA', hfB', hfηA', hfηB'⟩, ⟨hsA', hsB', hsηA', hsηB'⟩,
      ⟨cA, cB, cηA, cηB⟩, hfwd', hadj'⟩ := hsubseq ns hns
    have hμ := kwcul_pair_unique A.1 B.1 hAc hBc hAB μA μB μA' μB' hsA hsB hsA' hsB'
      (fun φ hφ => (hfwd φ hφ).symm.trans (hfwd' φ hφ))
    have hη := kwcul_pair_unique A.1 B.1 hAc hBc hAB ηA ηB ηA' ηB' hsηA hsηB hsηA' hsηB'
      (fun φ hφ => (hadj φ hφ).symm.trans (hadj' φ hφ))
    obtain ⟨rfl, rfl⟩ := hμ
    obtain ⟨rfl, rfl⟩ := hη
    exact ⟨κ, cA, cB, cηA, cηB⟩
  refine ⟨μA, μB, ηA, ηB, hfA, hfB, hfηA, hfηB, hsA, hsB, hsηA, hsηB, ?_, ?_, ?_, ?_, hfwd,
    hadj⟩
  · intro f hf
    exact kwcul_tendsto_of_subseq fun ns hns => by
      obtain ⟨κ, h1, -⟩ := hsame ns hns
      exact ⟨κ, h1 f hf⟩
  · intro f hf
    exact kwcul_tendsto_of_subseq fun ns hns => by
      obtain ⟨κ, -, h1, -⟩ := hsame ns hns
      exact ⟨κ, h1 f hf⟩
  · intro f hf
    exact kwcul_tendsto_of_subseq fun ns hns => by
      obtain ⟨κ, -, -, h1, -⟩ := hsame ns hns
      exact ⟨κ, h1 f hf⟩
  · intro f hf
    exact kwcul_tendsto_of_subseq fun ns hns => by
      obtain ⟨κ, -, -, -, h1⟩ := hsame ns hns
      exact ⟨κ, h1 f hf⟩

end GKEK.Internal.Capacity
