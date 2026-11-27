/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessJoinedInSide
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessSmoothArc

/-! # Smooth access arcs with energy and clearance bounds -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): smooth an access
path in one side of a disjoint open cover while preserving the initial segment and its clearance
bounds. -/
theorem accessSmoothArc_withClearance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hDim : 1 < Module.rank ℝ F) {S T bridge collar : Set F}
    {x v y : F} {energy : F → ℝ} {low bound : ℝ} (hEnergy : Continuous energy)
    (hLevels : low ≤ bound) (hS : IsOpen S) (hT : IsOpen T) (hST : Disjoint S T)
    (hCover : {p | energy p < low} ⊆ S ∪ T) (hv : v ≠ 0) (hx : low ≤ energy x)
    (hwy : x + v ≠ y) (hpath : JoinedIn {p | energy p < low} (x + v) y)
    (haxis : MapsTo (fun t : ℝ => x + t • v) (Icc (0 : ℝ) 1) S)
    (hPrefixClear : ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∉ bridge)
    (hPrefixEnergy : ∀ t ∈ Icc (0 : ℝ) 1, energy (x + t • v) ≤ bound)
    (hLowClear : ∀ p, energy p < low → p ∉ bridge ∧ p ∉ collar) :
    ∃ α : ℝ → F, ∃ τ k tOld : ℝ,
      ContDiff ℝ ∞ α ∧ InjOn α (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasFDerivWithinAt α (fderiv ℝ α t) (Icc (0 : ℝ) 1) t ∧
          fderiv ℝ α t ≠ 0) ∧
      0 < τ ∧ τ < tOld ∧ tOld < 1 ∧ 0 < k ∧
      (∀ t ∈ Icc (0 : ℝ) τ, α t = x + (k * t) • v) ∧
      α tOld = x + v ∧ α 0 = x ∧ α 1 = y ∧ range α ⊆ S ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, α t ∉ bridge) ∧
      (∀ t ∈ Ioc τ 1, α t ∉ collar ∧ energy (α t) < low) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, energy (α t) ≤ bound := by
  let Ω : Set F := {p | energy p < low}
  have hΩ : IsOpen Ω := by
    change IsOpen (energy ⁻¹' Iio low)
    exact isOpen_Iio.preimage hEnergy
  have hxS : x + v ∈ S := by
    simpa using haxis ⟨zero_le_one, le_rfl⟩
  have hpathS : JoinedIn (Ω ∩ S) (x + v) y :=
    accessJoinedIn_inter_of_disjoint_cover hS hT hST hCover hxS hpath
  have hΩS : IsOpen (Ω ∩ S) := hΩ.inter hS
  have hxΩ : x ∉ Ω := by
    change ¬ energy x < low
    exact not_lt_of_ge hx
  have hxΩS : x ∉ Ω ∩ S := fun hp => hxΩ hp.1
  obtain ⟨α, τ, k, tOld, hαsmooth, hαinj, hαderiv, hτ, hτold, htOld, hk, hkτ,
      hαprefix, hαold, hαend, hαtail, hαrange⟩ :=
    accessSmoothArc hDim hΩS hS (fun _ hp => hp.2) hv hxΩS haxis hpathS hwy
  have hαzero : α 0 = x := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) τ := ⟨le_rfl, hτ.le⟩
    rw [hαprefix 0 h0]
    simp
  have hαbridge : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∉ bridge := by
    intro t ht
    by_cases htail : τ < t
    · have htTail : t ∈ Ioc τ 1 := ⟨htail, ht.2.le⟩
      exact (hLowClear (α t) (hαtail htTail).1).1
    · have htPrefix : t ∈ Icc (0 : ℝ) τ := ⟨ht.1.le, le_of_not_gt htail⟩
      have hktpos : 0 < k * t := mul_pos hk ht.1
      have hktle : k * t ≤ 1 := by
        calc
          k * t ≤ k * τ := mul_le_mul_of_nonneg_left (le_of_not_gt htail) hk.le
          _ ≤ 1 := hkτ.le
      rw [hαprefix t htPrefix]
      exact hPrefixClear (k * t) ⟨hktpos, hktle⟩
  have hαcollar : ∀ t ∈ Ioc τ 1, α t ∉ collar ∧ energy (α t) < low := by
    intro t ht
    exact ⟨(hLowClear (α t) (hαtail ht).1).2, (hαtail ht).1⟩
  have hαenergy : ∀ t ∈ Icc (0 : ℝ) 1, energy (α t) ≤ bound := by
    intro t ht
    by_cases htτ : t ≤ τ
    · have htPrefix : t ∈ Icc (0 : ℝ) τ := ⟨ht.1, htτ⟩
      have hktnonneg : 0 ≤ k * t := mul_nonneg hk.le ht.1
      have hktle : k * t ≤ 1 := by
        calc
          k * t ≤ k * τ := mul_le_mul_of_nonneg_left htτ hk.le
          _ ≤ 1 := hkτ.le
      rw [hαprefix t htPrefix]
      exact hPrefixEnergy (k * t) ⟨hktnonneg, hktle⟩
    · have htTail : t ∈ Ioc τ 1 := ⟨lt_of_not_ge htτ, ht.2⟩
      exact (le_of_lt (hαtail htTail).1).trans hLevels
  exact ⟨α, τ, k, tOld, hαsmooth, hαinj, hαderiv, hτ, hτold, htOld, hk,
    hαprefix, hαold, hαzero, hαend, hαrange, hαbridge, hαcollar, hαenergy⟩

end GKEK.Internal.Diffusive
