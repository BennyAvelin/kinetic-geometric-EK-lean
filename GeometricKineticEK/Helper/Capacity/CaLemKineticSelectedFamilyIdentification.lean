/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryUniqueness

/-! # Pointwise identification of stationary penalty families -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem kineticSelectedFamily_eq_of_gibbs_ae {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ)
    {f g : C(GKEK.Phase d, ℝ)}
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
      unfold GKEK.ham
      fun_prop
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
  exact congrFun (Measure.eq_of_ae_eq hfe f.continuous g.continuous) x

/-- The selected family identification step in the proof of Lemma (ca:lem:kinetic-weak-capacity):
stationary families with the same penalty equation agree pointwise, and their pointwise rate limits
are therefore equal. -/
theorem kineticSelectedFamilyPointwiseIdentification {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (direction : GKEK.KineticOperatorDirection)
    (hk₁ hk₂ : {r : ℝ // 0 < r} →
      {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (h₁ h₂ : GKEK.Phase d → ℝ)
    (hstationary₁ : ∀ k, GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε
      (hk₁ k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk₁ k).1 x))
    (hstationary₂ : ∀ k, GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε
      (hk₂ k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk₂ k).1 x))
    (hpoint₁ : ∀ x, Tendsto (fun k => (hk₁ k).1 x) atTop (𝓝 (h₁ x)))
    (hpoint₂ : ∀ x, Tendsto (fun k => (hk₂ k).1 x) atTop (𝓝 (h₂ x))) :
    (∀ k x, (hk₁ k).1 x = (hk₂ k).1 x) ∧ ∀ x, h₁ x = h₂ x := by
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hinteriorUnion : interior (A.1 ∪ B.1) = interior A.1 ∪ interior B.1 := by
    apply interior_union_of_disjoint_closure
    rw [hAclosed.closure_eq, hBclosed.closure_eq]
    exact hAB
  have hfamilies : ∀ k x, (hk₁ k).1 x = (hk₂ k).1 x := by
    intro k x
    let f₁ : GKEK.Phase d → ℝ := (hk₁ k).1
    let f₂ : GKEK.Phase d → ℝ := (hk₂ k).1
    let r₁ : GKEK.Phase d → ℝ := fun y =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) y -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) y * f₁ y
    let r₂ : GKEK.Phase d → ℝ := fun y =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) y -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) y * f₂ y
    have hr : ∀ y, r₁ y - r₂ y =
        -k.1 * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) y *
          (f₁ y - f₂ y) := by
      intro y
      dsimp [r₁, r₂]
      rw [← hinteriorUnion]
      ring
    have hbdd : ∃ C : ℝ, ∀ y, |f₁ y| ≤ C ∧ |f₂ y| ≤ C := by
      refine ⟨1, ?_⟩
      intro y
      have hf₁ := (hk₁ k).2 y
      have hf₂ := (hk₂ k).2 y
      change 0 ≤ f₁ y ∧ f₁ y ≤ 1 at hf₁
      change 0 ≤ f₂ y ∧ f₂ y ≤ 1 at hf₂
      exact ⟨by rw [abs_of_nonneg hf₁.1]; exact hf₁.2,
        by rw [abs_of_nonneg hf₂.1]; exact hf₂.2⟩
    obtain ⟨_, _, _, _, _, hae⟩ := kineticSoftStationaryUniqueness hd U hUlip hU0
      hUconf γ ε k.1 hγ hε k.2 A B hAB direction f₁ f₂ r₁ r₂
      (hstationary₁ k) (hstationary₂ k) hr hbdd
    have hEq : (hk₁ k).1 = (hk₂ k).1 :=
      kineticSelectedFamily_eq_of_gibbs_ae U hUlip ε hae
    exact congrArg (fun f : C(GKEK.Phase d, ℝ) => f x) hEq
  refine ⟨hfamilies, ?_⟩
  intro x
  have h₂' : Tendsto (fun k => (hk₁ k).1 x) atTop (𝓝 (h₂ x)) :=
    Filter.Tendsto.congr' (Filter.Eventually.of_forall fun k => (hfamilies k x).symm)
      (hpoint₂ x)
  exact tendsto_nhds_unique (hpoint₁ x) h₂'

end GKEK.Internal.Capacity

end
