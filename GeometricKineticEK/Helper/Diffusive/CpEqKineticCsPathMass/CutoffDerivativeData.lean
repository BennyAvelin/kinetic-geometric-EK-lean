/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Derivative data for the kinetic Cauchy–Schwarz cutoff profile
-/

@[expose] public section

open Filter Set Topology
open scoped Topology ContDiff

namespace GKEK.Internal.Diffusive

private theorem kineticCsCutoffDerivativeDataConvexAntitoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s) :
    AntitoneOn g (Set.Iic 0) := by
  intro x hx y hy hxy
  change x ≤ 0 at hx
  change y ≤ 0 at hy
  by_cases hx0 : x = 0
  · subst x
    have : y = 0 := le_antisymm hy hxy
    subst y
    rfl
  have hxneg : x < 0 := lt_of_le_of_ne hx hx0
  let r : ℝ := y / x
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg_of_nonpos hy hxneg.le
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact div_le_one_of_neg hxneg |>.2 hxy
  have hrepr : (1 - r) • (0 : ℝ) + r • x = y := by
    dsimp [r]
    field_simp [ne_of_lt hxneg]
    ring
  have hseg : g ((1 - r) • (0 : ℝ) + r • x) ≤ max (g 0) (g x) :=
    hg.le_on_segment' (by simp) (by simp) (by linarith) hr0 (by ring)
  rw [hrepr, hg0, max_eq_right (hgnonneg x)] at hseg
  exact hseg

private theorem kineticCsCutoffDerivativeDataConvexMonotoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s) :
    MonotoneOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  by_cases hy0 : y = 0
  · subst y
    have : x = 0 := le_antisymm hxy hx
    subst x
    rfl
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  let r : ℝ := x / y
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact div_nonneg hx hypos.le
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact div_le_one_of_le₀ hxy hypos.le
  have hrepr : (1 - r) • (0 : ℝ) + r • y = x := by
    dsimp [r]
    field_simp [ne_of_gt hypos]
    ring
  have hseg : g ((1 - r) • (0 : ℝ) + r • y) ≤ max (g 0) (g y) :=
    hg.le_on_segment' (by simp) (by simp) (by linarith) hr0 (by ring)
  rw [hrepr, hg0, max_eq_right (hgnonneg y)] at hseg
  exact hseg

private theorem kineticCsCutoffDerivativeDataMonotoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (fun s => theta.toFun (g s / δ)) (Set.Iic 0) := by
  have hmono := kineticCsCutoffDerivativeDataConvexAntitoneLeft hg hg0 hgnonneg
  intro x hx y hy hxy
  apply theta.antitone
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg y) hδ.le)
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg x) hδ.le)
  · exact (div_le_div_iff_of_pos_right hδ).2 (hmono hx hy hxy)

private theorem kineticCsCutoffDerivativeDataAntitoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun s => theta.toFun (g s / δ)) (Set.Ici 0) := by
  have hmono := kineticCsCutoffDerivativeDataConvexMonotoneRight hg hg0 hgnonneg
  intro x hx y hy hxy
  apply theta.antitone
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg x) hδ.le)
  · exact Set.mem_Ici.mpr (div_nonneg (hgnonneg y) hδ.le)
  · exact (div_le_div_iff_of_pos_right hδ).2 (hmono hx hy hxy)

private theorem kineticCsCutoffDerivativeDataDerivSigns {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    (∀ s < 0, 0 ≤ deriv (fun t => theta.toFun (g t / δ)) s) ∧
    (∀ s > 0, deriv (fun t => theta.toFun (g t / δ)) s ≤ 0) := by
  constructor
  · intro s hs
    rw [← derivWithin_of_mem_nhds (Iic_mem_nhds hs)]
    exact (kineticCsCutoffDerivativeDataMonotoneLeft hg hg0 hgnonneg theta hδ).derivWithin_nonneg
  · intro s hs
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
    exact (kineticCsCutoffDerivativeDataAntitoneRight hg hg0 hgnonneg theta hδ).derivWithin_nonpos

private theorem kineticCsCutoffDerivativeDataLocallyLipschitz {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ : ℝ} (hδ : 0 < δ) :
    LocallyLipschitz (fun s => theta.toFun (g s / δ)) := by
  let f : ℝ → ℝ := fun s => g s / δ
  have hgLip : LocallyLipschitz g := hg.locallyLipschitz
  have hscale : ContDiff ℝ 1 (fun t : ℝ => t / δ) := by fun_prop
  have hfLip : LocallyLipschitz f := by
    simpa [f, Function.comp_def] using hscale.locallyLipschitz.comp hgLip
  have hfcont : Continuous f := hfLip.continuous
  have hfnonneg : ∀ s, f s ∈ Set.Ici (0 : ℝ) := by
    intro s
    exact Set.mem_Ici.mpr (div_nonneg (hgnonneg s) hδ.le)
  have hthetaC1 : ContDiffOn ℝ 1 theta.toFun (Set.Ici (0 : ℝ)) :=
    theta.smooth.of_le (by norm_num)
  have hthetaLip : LocallyLipschitzOn (Set.Ici (0 : ℝ)) theta.toFun :=
    hthetaC1.locallyLipschitzOn (convex_Ici 0)
  intro s
  obtain ⟨Kf, Vf, hVf, hf⟩ := hfLip s
  obtain ⟨Kθ, Vθ, hVθ, hθ⟩ := hthetaLip (hfnonneg s)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hVθ
  let W := Metric.ball (f s) r
  have hW : W ∈ 𝓝 (f s) := Metric.ball_mem_nhds _ hr
  have hpre : f ⁻¹' W ∈ 𝓝 s := hfcont.continuousAt.preimage_mem_nhds hW
  let V := Vf ∩ f ⁻¹' W
  have hV : V ∈ 𝓝 s := inter_mem hVf hpre
  refine ⟨Kθ * Kf, V, hV, ?_⟩
  intro x hx y hy
  have hxVf : x ∈ Vf := hx.1
  have hyVf : y ∈ Vf := hy.1
  have hxf : f x ∈ W := hx.2
  have hyf : f y ∈ W := hy.2
  have hxθ : f x ∈ Vθ := hball ⟨hxf, hfnonneg x⟩
  have hyθ : f y ∈ Vθ := hball ⟨hyf, hfnonneg y⟩
  calc
    edist (theta.toFun (f x)) (theta.toFun (f y)) ≤ Kθ * edist (f x) (f y) :=
      hθ hxθ hyθ
    _ ≤ Kθ * (Kf * edist x y) := by gcongr; exact hf hxVf hyVf
    _ = (Kθ * Kf) * edist x y := by rw [mul_assoc]

private theorem kineticCsCutoffDerivativeDataAbsolutelyContinuousOrdered {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ a b : ℝ} (hδ : 0 < δ) (_hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun s => theta.toFun (g s / δ)) a b := by
  have hψlip := kineticCsCutoffDerivativeDataLocallyLipschitz hg hgnonneg theta hδ
  have hψlipOn : LocallyLipschitzOn (Set.uIcc a b)
      (fun s => theta.toFun (g s / δ)) :=
    (locallyLipschitzOn_univ.mpr hψlip).mono (by simp)
  obtain ⟨K, hK⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc hψlipOn
  simpa [Set.uIcc_of_le _hab] using hK.absolutelyContinuousOnInterval

private theorem kineticCsCutoffDerivativeDataAbsolutelyContinuous {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ a b : ℝ} (hδ : 0 < δ) :
    AbsolutelyContinuousOnInterval (fun s => theta.toFun (g s / δ)) a b := by
  rcases le_total a b with hab | hba
  · exact kineticCsCutoffDerivativeDataAbsolutelyContinuousOrdered
      hg hgnonneg theta hδ hab
  · exact (kineticCsCutoffDerivativeDataAbsolutelyContinuousOrdered
      hg hgnonneg theta hδ hba).symm

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-mass): the cutoff profile is absolutely
continuous on either interval and its derivative has the source's signs on the two sides of zero. -/
theorem kineticCsCutoffProfileDerivativeData {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (hgnonneg : ∀ s, 0 ≤ g s)
    (theta : KineticProfileCutoff) {δ a b : ℝ} (hδ : 0 < δ) :
    let ψ := fun s => theta.toFun (g s / δ)
    AbsolutelyContinuousOnInterval ψ a 0 ∧ AbsolutelyContinuousOnInterval ψ 0 b ∧
      (∀ s < 0, 0 ≤ deriv ψ s) ∧ (∀ s > 0, deriv ψ s ≤ 0) := by
  let ψ : ℝ → ℝ := fun s => theta.toFun (g s / δ)
  change AbsolutelyContinuousOnInterval ψ a 0 ∧ AbsolutelyContinuousOnInterval ψ 0 b ∧
    (∀ s < 0, 0 ≤ deriv ψ s) ∧ (∀ s > 0, deriv ψ s ≤ 0)
  have hACleft := kineticCsCutoffDerivativeDataAbsolutelyContinuous
    hg hgnonneg theta (δ := δ) (a := a) (b := 0) hδ
  have hACright := kineticCsCutoffDerivativeDataAbsolutelyContinuous
    hg hgnonneg theta (δ := δ) (a := 0) (b := b) hδ
  have hSigns := kineticCsCutoffDerivativeDataDerivSigns hg hg0 hgnonneg theta hδ
  exact ⟨by simpa [ψ] using hACleft,
    by simpa [ψ] using hACright,
    by simpa [ψ] using hSigns.1,
    by simpa [ψ] using hSigns.2⟩

end GKEK.Internal.Diffusive
