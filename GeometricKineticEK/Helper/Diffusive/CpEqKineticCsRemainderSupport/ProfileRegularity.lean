/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsLifting

/-! # Small-temperature regularity of the kinetic Cauchy--Schwarz profile -/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace GKEK.Internal.Diffusive

/-- The one-dimensional profile in equation (cp:eq:kinetic-cs-remainder-support) is eventually `C¹`,
has compactly supported derivative inside the reduced bridge, and has fixed core tails. -/
theorem kinetic_cs_profile_eventually_regular
    (theta : KineticProfileCutoff) (g delta : ℝ → ℝ) (I : Set ℝ)
    (sMinus sPlus scMinus scPlus r : ℝ) (hr : 0 < r)
    (hI : I = Set.Ioo sMinus sPlus)
    (hIprofile : I = {s | g s < 4 * r})
    (hCore : {s | g s < r / 8} = Set.Ioo scMinus scPlus)
    (hg : LocallyLipschitz g) (hgNonneg : ∀ s, 0 ≤ g s) (hgZero : g 0 = 0)
    (hδ : ∀ ε, 0 < ε → 0 < delta ε)
    (hδLimit : Tendsto delta (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε, 0 < ε → ε < τ →
      let f := (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
      ContDiff ℝ 1 f ∧ (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ≤ scMinus, f s = 1) ∧ (∀ s ≥ scPlus, f s = 0) ∧
      HasCompactSupport (deriv f) ∧ tsupport (deriv f) ⊆ I := by
  have hδevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), delta ε < r / 16 :=
    hδLimit.eventually (Iio_mem_nhds (by positivity : 0 < r / 16))
  have hδevent' : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Set.Ioi 0 → delta ε < r / 16 :=
    eventually_nhdsWithin_iff.mp hδevent
  obtain ⟨τ, hτ, hδsmall⟩ := Metric.eventually_nhds_iff.mp hδevent'
  refine ⟨τ, hτ, ?_⟩
  intro ε hε hετ
  have hδlt : delta ε < r / 16 := by
    apply hδsmall
    · simpa [Real.dist_eq, abs_of_pos hε] using hετ
    · exact hε
  have hbounded : Bornology.IsBounded {s | g s < r / 8} := by
    rw [hCore]
    exact Metric.isBounded_Ioo scMinus scPlus
  have hcut : 2 * delta ε < r / 8 := by
    nlinarith
  have hcutBridge : 2 * delta ε < 4 * r := by
    nlinarith [hr]
  have hdeltaPos := hδ ε hε
  let f := (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
  rcases kineticCsLiftingProfileRegularity theta g delta I sMinus sPlus
      scMinus scPlus (r / 8) r ε hI hIprofile hε hdeltaPos hcut hcutBridge hcut
      hCore hg hgNonneg hgZero hbounded with
    ⟨_, hfC1, _, hfRange, _, _, hfLeft, hfRight⟩
  have hfC1' : ContDiff ℝ 1 f := by
    simpa [f] using hfC1
  have hfRange' : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [f] using hfRange
  have hfLeft' : ∀ s ≤ scMinus, f s = 1 := by
    simpa [f] using hfLeft
  have hfRight' : ∀ s ≥ scPlus, f s = 0 := by
    simpa [f] using hfRight
  have hderivSupport : Function.support (deriv f) ⊆ Set.Icc scMinus scPlus := by
    intro s hs
    have hsne : deriv f s ≠ 0 := Function.mem_support.mp hs
    constructor
    · by_contra hleft
      have hleft' : s < scMinus := lt_of_not_ge hleft
      have hev : f =ᶠ[𝓝 s] (fun _ : ℝ => 1) := by
        filter_upwards [eventually_lt_nhds hleft'] with t ht
        exact hfLeft' t (le_of_lt ht)
      have hderiv := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
      exact hsne (by simpa using hderiv.deriv)
    · by_contra hright
      have hright' : scPlus < s := lt_of_not_ge hright
      have hev : f =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
        filter_upwards [eventually_gt_nhds hright'] with t ht
        exact hfRight' t (le_of_lt ht)
      have hderiv := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      exact hsne (by simpa using hderiv.deriv)
  have hderivCompact : HasCompactSupport (deriv f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hderivSupport
  have htsIcc : tsupport (deriv f) ⊆ Set.Icc scMinus scPlus := by
    rw [tsupport]
    exact closure_minimal hderivSupport isClosed_Icc
  have hzeroCore : (0 : ℝ) ∈ Set.Ioo scMinus scPlus := by
    rw [← hCore]
    change g 0 < r / 8
    rw [hgZero]
    linarith
  have hsc : scMinus < scPlus := (Set.mem_Ioo.mp hzeroCore).1.trans
    (Set.mem_Ioo.mp hzeroCore).2
  have hclosed : IsClosed {s | g s ≤ r / 8} :=
    isClosed_le hg.continuous continuous_const
  have hcoreSub : Set.Ioo scMinus scPlus ⊆ {s | g s ≤ r / 8} := by
    intro s hs
    have hs' : s ∈ {t | g t < r / 8} := by rw [hCore]; exact hs
    change g s < r / 8 at hs'
    exact le_of_lt hs'
  have hcoreClosure : closure (Set.Ioo scMinus scPlus) ⊆ {s | g s ≤ r / 8} :=
    closure_minimal hcoreSub hclosed
  have hcc : closure (Set.Ioo scMinus scPlus) = Set.Icc scMinus scPlus :=
    closure_Ioo (ne_of_lt hsc)
  have hccSub : Set.Icc scMinus scPlus ⊆ I := by
    intro s hs
    rw [hIprofile]
    change g s < 4 * r
    have hs' : s ∈ closure (Set.Ioo scMinus scPlus) := by rw [hcc]; exact hs
    have hgsmall : g s ≤ r / 8 := hcoreClosure hs'
    nlinarith [hr]
  have htsI : tsupport (deriv f) ⊆ I := htsIcc.trans hccSub
  exact ⟨hfC1', hfRange', hfLeft', hfRight', hderivCompact, htsI⟩

end GKEK.Internal.Diffusive
