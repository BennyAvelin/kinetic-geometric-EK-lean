/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Derivative data of the cutoff profile in the path-access error estimate

A step in the proof of equation (cp:eq:kinetic-cs-path-access-error). For a convex nonnegative
longitudinal profile `g` and the fixed cutoff `θ`, the derivative of `s ↦ θ(g(s)/δ)` on a bounded
open set is bounded by `C / δ` uniformly in `δ > 0`, and vanishes unless `δ < g s < 2 δ`. -/

@[expose] public section

open Filter Set Topology
open scoped Topology ContDiff NNReal

namespace GKEK.Internal.Diffusive

/-- Clamping the argument at `2` does not change the cutoff on `[0, ∞)`. -/
private theorem kineticCsPathAccessCutoffDataClampEq (θ : KineticProfileCutoff) (x : ℝ) :
    θ.toFun (min x 2) = θ.toFun x := by
  rcases le_total x 2 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, θ.zero 2 le_rfl, θ.zero x h]

/-- The cutoff is Lipschitz on `[0, ∞)`, after clamping the argument at `2`. -/
private theorem kineticCsPathAccessCutoffDataLipschitz (θ : KineticProfileCutoff) :
    ∃ K : ℝ≥0, ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
      |θ.toFun x - θ.toFun y| ≤ K * |x - y| := by
  have hsmooth : ContDiffOn ℝ ∞ θ.toFun (Icc (0 : ℝ) 2) := θ.smooth.mono Icc_subset_Ici_self
  obtain ⟨K, hK⟩ := hsmooth.exists_lipschitzOnWith (by simp) (convex_Icc 0 2) isCompact_Icc
  refine ⟨K, fun x hx y hy => ?_⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hmx : min x 2 ∈ Icc (0 : ℝ) 2 := ⟨le_min hx' (by norm_num), min_le_right _ _⟩
  have hmy : min y 2 ∈ Icc (0 : ℝ) 2 := ⟨le_min hy' (by norm_num), min_le_right _ _⟩
  have h1 := hK.dist_le_mul _ hmx _ hmy
  rw [Real.dist_eq, Real.dist_eq, kineticCsPathAccessCutoffDataClampEq θ,
    kineticCsPathAccessCutoffDataClampEq θ] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (by simpa using abs_min_sub_min_le_max x 2 y 2) K.coe_nonneg)

/-- Off the layer `δ < g < 2 δ`, the cutoff composite has a local extremum, so its derivative
vanishes. -/
private theorem kineticCsPathAccessCutoffDataDerivEqZero (θ : KineticProfileCutoff)
    {g : ℝ → ℝ} (hgn : ∀ s, 0 ≤ g s) {δ : ℝ} (hδ : 0 < δ) {s : ℝ}
    (h : g s ≤ δ ∨ 2 * δ ≤ g s) :
    deriv (fun t => θ.toFun (g t / δ)) s = 0 := by
  have hnn : ∀ t, 0 ≤ g t / δ := fun t => div_nonneg (hgn t) hδ.le
  rcases h with h | h
  · have hs : θ.toFun (g s / δ) = 1 :=
      θ.one _ ⟨hnn s, by rw [div_le_one hδ]; exact h⟩
    refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    change θ.toFun (g t / δ) ≤ θ.toFun (g s / δ)
    rw [hs]
    exact (θ.range _ (hnn t)).2
  · have hs : θ.toFun (g s / δ) = 0 := θ.zero _ (by rw [le_div_iff₀ hδ]; linarith)
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    change θ.toFun (g s / δ) ≤ θ.toFun (g t / δ)
    rw [hs]
    exact (θ.range _ (hnn t)).1

/-- The cutoff composite is Lipschitz with constant `K * L / δ` on a set where `g` is
`L`-Lipschitz. -/
private theorem kineticCsPathAccessCutoffDataComposite (θ : KineticProfileCutoff)
    {g : ℝ → ℝ} (hgn : ∀ s, 0 ≤ g s) {I : Set ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L g I)
    {K : ℝ≥0} (hK : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), |θ.toFun x - θ.toFun y| ≤ K * |x - y|)
    {δ : ℝ} (hδ : 0 < δ) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    |θ.toFun (g s / δ) - θ.toFun (g t / δ)| ≤ (K * L / δ) * |s - t| := by
  have h1 := hK (g s / δ) (div_nonneg (hgn s) hδ.le) (g t / δ) (div_nonneg (hgn t) hδ.le)
  have h2 := hL.dist_le_mul s hs t ht
  rw [Real.dist_eq, Real.dist_eq] at h2
  have h3 : |g s / δ - g t / δ| ≤ L / δ * |s - t| := by
    rw [← sub_div, abs_div, abs_of_pos hδ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    exact h2
  calc |θ.toFun (g s / δ) - θ.toFun (g t / δ)| ≤ K * |g s / δ - g t / δ| := h1
    _ ≤ K * (L / δ * |s - t|) := by gcongr
    _ = (K * L / δ) * |s - t| := by ring

/-- **Cutoff derivative data** (a step in the proof of equation
(cp:eq:kinetic-cs-path-access-error)). For a convex nonnegative profile `g` and a bounded open set
`I`, there is a constant `C > 0`, independent of `δ > 0`, with `|ψ| ≤ C / δ` for `ψ = (θ (g / δ))'`
on `I`, and `ψ ≠ 0` only where `δ < g < 2 δ`. -/
theorem kineticCsPathAccessCutoffData (theta : KineticProfileCutoff) (g : ℝ → ℝ)
    (hg : ConvexOn ℝ univ g) (hgn : ∀ s, 0 ≤ g s) (I : Set ℝ) (hIo : IsOpen I)
    (hIb : Bornology.IsBounded I) :
    ∃ C > 0, ∀ δ > 0, ∀ s ∈ I,
      let ψ := deriv (fun t => theta.toFun (g t / δ)) s
      |ψ| ≤ C / δ ∧ (ψ ≠ 0 → δ < g s ∧ g s < 2 * δ) := by
  obtain ⟨K, hK⟩ := kineticCsPathAccessCutoffDataLipschitz theta
  have hcpt : IsCompact (closure I) := hIb.isCompact_closure
  obtain ⟨L, hL⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcpt
  refine ⟨K * L + 1, by positivity, fun δ hδ s hs => ?_⟩
  intro ψ
  refine ⟨?_, fun hne => ?_⟩
  · let M : ℝ≥0 := ⟨K * L / δ, by positivity⟩
    have hlip : LipschitzOnWith M (fun t => theta.toFun (g t / δ)) I := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact kineticCsPathAccessCutoffDataComposite theta hgn (hL.mono subset_closure) hK hδ ha hb
    have h := norm_deriv_le_of_lipschitzOn (hIo.mem_nhds hs) hlip
    have h' : |ψ| ≤ K * L / δ := h
    refine h'.trans ?_
    gcongr
    linarith
  · by_contra hcon
    refine hne (kineticCsPathAccessCutoffDataDerivEqZero theta hgn hδ ?_)
    by_cases h1 : g s ≤ δ
    · exact Or.inl h1
    · refine Or.inr ?_
      by_contra h2
      exact hcon ⟨lt_of_not_ge h1, by linarith [not_le.mp h2]⟩

end GKEK.Internal.Diffusive
