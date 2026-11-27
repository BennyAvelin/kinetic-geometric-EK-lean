/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Compact transverse Gibbs sublevels

The compact sublevels step in the proof of Lemma (sh:lem:gibbs). -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Cusp

private theorem cuspGibbsClosureBounds {N : ℕ} (S : CuspGibbsSetup N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ closure (cuspGibbsWell S)) :
    y ∈ S.Y₀ ∧ S.G y ∈ Icc 0 S.rstar := by
  have hy₀ : y ∈ S.Y₀ := S.compactSublevel_subset hy
  have hopen : IsOpen (S.Y₀ ∩ {y | S.rstar < S.G y}) :=
    (S.G_convex.continuousOn S.Y₀_open).isOpen_inter_preimage S.Y₀_open isOpen_Ioi
  have hclosed : IsClosed {y | y ∉ S.Y₀ ∨ S.G y ≤ S.rstar} := by
    have hset : {y | y ∉ S.Y₀ ∨ S.G y ≤ S.rstar} =
        (S.Y₀ ∩ {y | S.rstar < S.G y})ᶜ := by
      ext x
      simp
    rw [hset]
    exact isClosed_compl_iff.mpr hopen
  have hbound := closure_minimal
    (show cuspGibbsWell S ⊆ {y | y ∉ S.Y₀ ∨ S.G y ≤ S.rstar} from by
      intro x hx
      change x ∈ S.Y₀ ∧ S.G x < S.rstar at hx
      simp [hx.1, le_of_lt hx.2]) hclosed hy
  rcases hbound with hnot | hle
  · exact (hnot hy₀).elim
  · exact ⟨hy₀, S.G_nonneg y hy₀, hle⟩

private theorem cuspGibbsWLower {N : ℕ} (S : CuspGibbsSetup N)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ closure (cuspGibbsWell S)) :
    7 * S.G y / 8 ≤ S.W y := by
  obtain ⟨hy₀, hG⟩ := cuspGibbsClosureBounds S hy
  have hmod := S.W_modulus y hy
  have hω := S.omega_eighth (S.G y) hG
  have habs := abs_le.mp hmod
  linarith

private theorem cuspGibbsWNonneg {N : ℕ} (S : CuspGibbsSetup N)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ closure (cuspGibbsWell S)) :
    0 ≤ S.W y := by
  have hG := (cuspGibbsClosureBounds S hy).2.1
  have hW := cuspGibbsWLower S hy
  nlinarith

/-- The low transverse energy sublevel is compact and lies inside the source-relative well. The
compact sublevels step in the proof of Lemma (sh:lem:gibbs), sourced. -/
theorem cuspCompactTransverseSublevels {N : ℕ} (S : CuspGibbsSetup N) (t : ℝ)
    (ht : t < 7 * S.rstar / 8) :
    IsCompact {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      z.1 ∈ closure (cuspGibbsWell S) ∧ cuspTransverseEnergy S.W z.1 z.2 ≤ t} ∧
      {z | z.1 ∈ closure (cuspGibbsWell S) ∧ cuspTransverseEnergy S.W z.1 z.2 ≤ t} ⊆
        cuspGibbsWell S ×ˢ Set.univ := by
  classical
  let R : ℝ := Real.sqrt (max (2 * t) 0)
  let K : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
    closure (cuspGibbsWell S) ×ˢ Metric.closedBall 0 R
  let A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
    {z | z.1 ∈ closure (cuspGibbsWell S) ∧ cuspTransverseEnergy S.W z.1 z.2 ≤ t}
  let E : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z => cuspTransverseEnergy S.W z.1 z.2
  have hKcompact : IsCompact K := by
    exact S.compactSublevel.prod (isCompact_closedBall 0 R)
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hRnonneg : 0 ≤ max (2 * t) 0 := le_max_right _ _
  have hA_subset : A ⊆ K := by
    intro z hz
    change z.1 ∈ closure (cuspGibbsWell S) ∧
      cuspTransverseEnergy S.W z.1 z.2 ≤ t at hz
    have hW := cuspGibbsWNonneg S hz.1
    have henergy : S.W z.1 + ‖z.2‖ ^ 2 / 2 ≤ t := by
      simpa [cuspTransverseEnergy] using hz.2
    have hmomentum_sq : ‖z.2‖ ^ 2 ≤ max (2 * t) 0 := by
      have ht_nonneg : 0 ≤ t := by nlinarith [hW, henergy]
      have hsq : ‖z.2‖ ^ 2 ≤ 2 * t := by nlinarith [hW, henergy]
      exact hsq.trans (le_max_left _ _)
    have hmomentum : ‖z.2‖ ≤ R := by
      change ‖z.2‖ ≤ Real.sqrt (max (2 * t) 0)
      exact (Real.le_sqrt (norm_nonneg _) hRnonneg).2 hmomentum_sq
    change z.1 ∈ closure (cuspGibbsWell S) ∧ z.2 ∈ Metric.closedBall 0 R
    exact ⟨hz.1, by simpa [Metric.mem_closedBall] using hmomentum⟩
  obtain ⟨V, _hVopen, hVsub, hWcontinuous⟩ := S.W_near_continuous
  have hWcontinuousOnK : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N) => S.W z.1) K := by
    apply hWcontinuous.comp' continuous_fst.continuousOn
    intro z hz
    exact hVsub (Set.mem_prod.mp (show z ∈
      closure (cuspGibbsWell S) ×ˢ Metric.closedBall 0 R from by simpa [K] using hz)).1
  have hkinetic : Continuous (fun z : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N) => ‖z.2‖ ^ 2 / 2) := by fun_prop
  have hEcontinuous : ContinuousOn E K := by
    change ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      S.W z.1 + ‖z.2‖ ^ 2 / 2) K
    exact hWcontinuousOnK.add hkinetic.continuousOn
  have hEclosed : IsClosed (K ∩ E ⁻¹' Set.Iic t) :=
    hEcontinuous.preimage_isClosed_of_isClosed hKclosed isClosed_Iic
  have hAeq : A = K ∩ E ⁻¹' Set.Iic t := by
    ext z
    constructor
    · intro hz
      exact ⟨hA_subset hz, by simpa [E, cuspTransverseEnergy] using hz.2⟩
    · rintro ⟨hzK, hzE⟩
      change z.1 ∈ closure (cuspGibbsWell S) ∧ z.2 ∈ Metric.closedBall 0 R at hzK
      exact ⟨hzK.1, by simpa [E, cuspTransverseEnergy] using hzE⟩
  have hAcompact : IsCompact A := by
    rw [hAeq]
    exact hKcompact.of_isClosed_subset hEclosed Set.inter_subset_left
  refine ⟨?_, ?_⟩
  · change IsCompact A
    exact hAcompact
  · change A ⊆ cuspGibbsWell S ×ˢ Set.univ
    intro z hz
    obtain ⟨hy₀, hG⟩ := cuspGibbsClosureBounds S hz.1
    have hW := cuspGibbsWLower S hz.1
    have henergy : S.W z.1 + ‖z.2‖ ^ 2 / 2 ≤ t := by
      simpa [cuspTransverseEnergy] using hz.2
    have hGlt : S.G z.1 < S.rstar := by
      by_contra hnot
      have hr : S.rstar ≤ S.G z.1 := le_of_not_gt hnot
      have henergy_lower : 7 * S.rstar / 8 ≤ cuspTransverseEnergy S.W z.1 z.2 := by
        have hnorm : 0 ≤ ‖z.2‖ ^ 2 / 2 := by positivity
        simp only [cuspTransverseEnergy]
        nlinarith [hW, hr, hnorm]
      change 7 * S.rstar / 8 ≤ S.W z.1 + ‖z.2‖ ^ 2 / 2 at henergy_lower
      linarith
    change z.1 ∈ cuspGibbsWell S ∧ z.2 ∈ Set.univ
    exact ⟨⟨hy₀, hGlt⟩, Set.mem_univ _⟩

end GKEK.Internal.Cusp

end
