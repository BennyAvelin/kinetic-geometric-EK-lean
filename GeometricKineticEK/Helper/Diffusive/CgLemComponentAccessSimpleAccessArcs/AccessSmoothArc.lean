/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessAffineWindow
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessSmoothArcOfWindow
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessSmoothRangeIn

/-! # Smooth embedded access arcs -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): smooth a path while
preserving an initial affine segment and keeping its full range in the prescribed open set. -/
theorem accessSmoothArc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hDim : 1 < Module.rank ℝ F) {Ω S : Set F} {x v y : F}
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hΩS : Ω ⊆ S) (hv : v ≠ 0) (hx : x ∉ Ω)
    (haxis : MapsTo (fun t : ℝ => x + t • v) (Icc (0 : ℝ) 1) S)
    (hpath : JoinedIn Ω (x + v) y) (hwy : x + v ≠ y) :
    ∃ α : ℝ → F, ∃ τ k tOld : ℝ,
      ContDiff ℝ ∞ α ∧ InjOn α (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasFDerivWithinAt α (fderiv ℝ α t) (Icc (0 : ℝ) 1) t ∧
          fderiv ℝ α t ≠ 0) ∧
      0 < τ ∧ τ < tOld ∧ tOld < 1 ∧ 0 < k ∧ k * τ < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) τ, α t = x + (k * t) • v) ∧
      α tOld = x + v ∧ α 1 = y ∧ MapsTo α (Ioc τ 1) Ω ∧ range α ⊆ S := by
  classical
  let line : ℝ → F := fun t => x + t • v
  obtain ⟨a, b, V, ha, ha1, hab, hV, hVc, hVΩ, hfix, hline, hw, hy⟩ :=
    accessAffineWindow (Ω := Ω) (x := x) (v := v) (y := y) hΩ hv hx hpath
  obtain ⟨α₀, τ, tOld, hα₀smooth, hα₀inj, hα₀deriv, hτ, hτold, htOld,
    hbτ, hα₀prefix, hα₀old, hα₀end, hα₀tail⟩ :=
    accessSmoothArc_of_window hDim hV hVc hv ha hab hfix hline hw hy hwy
  have hb : 0 < b := lt_trans ha hab
  have hα₀image : MapsTo α₀ (Icc (0 : ℝ) 1) S := by
    intro t ht
    by_cases htτ : t ≤ τ
    · have htPrefix : t ∈ Icc (0 : ℝ) τ := ⟨ht.1, htτ⟩
      have hbt0 : 0 ≤ b * t := mul_nonneg (le_of_lt hb) ht.1
      have hbt1 : b * t ≤ 1 := by
        calc
          b * t ≤ b * τ := mul_le_mul_of_nonneg_left htτ (le_of_lt hb)
          _ = a := hbτ
          _ ≤ 1 := ha1.le
      rw [hα₀prefix t htPrefix]
      exact haxis ⟨hbt0, hbt1⟩
    · have htTail : t ∈ Ioc τ 1 := ⟨lt_of_not_ge htτ, ht.2⟩
      exact hΩS (hVΩ (hα₀tail htTail))
  obtain ⟨ρ, hρsmooth, hρeq, hρrange⟩ :=
    accessSmoothRangeIn (S := S) hS hα₀smooth.continuous hα₀image
  let α : ℝ → F := α₀ ∘ ρ
  have hρid : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = t := by
    intro t ht
    simpa only [id_eq] using hρeq.self_of_nhdsSet ht
  have hαsmooth : ContDiff ℝ ∞ α := by
    exact hα₀smooth.comp hρsmooth
  have hαinj : InjOn α (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply hα₀inj
    calc
      α₀ s = α s := by simp [α, hρid s hs]
      _ = α t := hst
      _ = α₀ t := by simp [α, hρid t ht]
  have hαlocal : ∀ t ∈ Icc (0 : ℝ) 1, α =ᶠ[𝓝 t] α₀ := by
    intro t ht
    have hρlocal : ρ =ᶠ[𝓝 t] id := hρeq.filter_mono (nhds_le_nhdsSet ht)
    filter_upwards [hρlocal] with s hs
    change α₀ (ρ s) = α₀ s
    simpa only [id_eq] using congrArg α₀ hs
  have hαderiv : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ α t ≠ 0 := by
    intro t ht
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hαlocal t ht)]
    exact hα₀deriv t
  have hαhas : ∀ t, HasFDerivAt α (fderiv ℝ α t) t := by
    intro t
    exact ((hαsmooth.differentiable (by simp) t).hasFDerivAt)
  have hαprefix : ∀ t ∈ Icc (0 : ℝ) τ, α t = x + (b * t) • v := by
    intro t ht
    have htUnit : t ∈ Icc (0 : ℝ) 1 :=
      ⟨ht.1, le_trans ht.2 (le_trans hτold.le htOld.le)⟩
    rw [show α t = α₀ t by simp [α, hρid t htUnit]]
    exact hα₀prefix t ht
  have hαold : α tOld = x + v := by
    rw [show α tOld = α₀ tOld by
      simp [α, hρid tOld ⟨le_trans (le_of_lt hτ) hτold.le, htOld.le⟩]]
    exact hα₀old
  have hαend : α 1 = y := by
    rw [show α 1 = α₀ 1 by simp [α, hρid 1 ⟨zero_le_one, le_rfl⟩]]
    exact hα₀end
  have hαtail : MapsTo α (Ioc τ 1) Ω := by
    intro t ht
    have htUnit : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_of_lt hτ) ht.1.le, ht.2⟩
    rw [show α t = α₀ t by simp [α, hρid t htUnit]]
    exact hVΩ (hα₀tail ht)
  have hαrange : range α ⊆ S := by
    simpa [α] using hρrange
  refine ⟨α, τ, b, tOld, hαsmooth, hαinj, ?_, hτ, hτold, htOld, hb, ?_,
    hαprefix, hαold, hαend, hαtail, hαrange⟩
  · intro t ht
    exact ⟨(hαhas t).hasFDerivWithinAt, hαderiv t ht⟩
  · rw [hbτ]
    exact ha1

end GKEK.Internal.Diffusive
