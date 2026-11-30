/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import GeometricKineticEK.Frozen.Defs.powerNumer
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCapacity
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleBUniformLeveling
public import GeometricKineticEK.Helper.Examples.WellMass.RemEkUniform

/-! # Uniform hitting-time asymptotics for the corner example -/

@[expose] public section

open Filter Topology Set Asymptotics

set_option linter.unusedVariables false

namespace GKEK.Internal.Examples.Corner

private lemma cornerPowerNumer_eq :
    GKEK.powerNumer GKEK.cornerU (EuclideanSpace.single 0 (-1 : ℝ))
      (fun _ : Fin 1 => (4 : ℝ)) (fun _ => (1 : ℝ)) =
    fun ε => (2 * Real.pi) ^ ((1 : ℝ) / 2) / 2 * ε ^ (3 / 2 : ℝ) := by
  funext ε
  have hk : GKEK.powerKappa (fun _ : Fin 1 => (4 : ℝ))
      (fun _ => (1 : ℝ)) = 1 / 2 := by
    norm_num [GKEK.powerKappa, Real.Gamma_two]
  have hU : GKEK.cornerU (EuclideanSpace.single 0 (-1 : ℝ)) = 0 := by
    norm_num [GKEK.cornerU]
  rw [GKEK.powerNumer, hk, hU]
  have hexp0 : -(0 : ℝ) / ε = 0 := by ring
  rw [hexp0, Real.exp_zero]
  simp only [Fin.sum_univ_one]
  rw [show ((1 : ℕ) : ℝ) / 2 + (1 : ℝ)⁻¹ = 3 / 2 by norm_num]
  ring_nf

private lemma cornerPowerFraction_eq (γ : ℝ) (hγ : 0 < γ) :
    (fun ε : ℝ => ((2 * Real.pi) ^ ((1 : ℝ) / 2) / 2 * ε ^ (3 / 2 : ℝ)) /
      (2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4 : ℝ)) *
        ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => γ * Real.Gamma (1 / 4 : ℝ) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) := by
  have hgamma : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hpow : ε ^ (3 / 2 : ℝ) / ε ^ (5 / 4 : ℝ) = ε ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hεpos]
    norm_num
  have hcoeff : ((2 * Real.pi) ^ ((1 : ℝ) / 2) / 2) /
      (2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4 : ℝ))) =
      γ * Real.Gamma (1 / 4 : ℝ) / 4 := by
    rw [Real.sqrt_eq_rpow]
    norm_num [Real.rpow_one]
    field_simp [ne_of_gt hγ, ne_of_gt hgamma, ne_of_gt hsqrt]
    norm_num
  have hexp : (Real.exp (-1 / ε))⁻¹ = Real.exp (1 / ε) := by
    rw [show -1 / ε = -(1 / ε) by ring]
    rw [Real.exp_neg, inv_inv]
  calc
    _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2) / 2) /
        (2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4 : ℝ)))) *
        (ε ^ (3 / 2 : ℝ) / ε ^ (5 / 4 : ℝ)) * (Real.exp (-1 / ε))⁻¹ := by
      field_simp [ne_of_gt hγ, ne_of_gt hgamma, ne_of_gt hsqrt, ne_of_gt hεpos,
        Real.exp_ne_zero]
    _ = γ * Real.Gamma (1 / 4 : ℝ) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε) := by
      rw [hcoeff, hpow, hexp]

private theorem cornerExpErrorTendsto (C c : ℝ) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => C * Real.exp (-c / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => c * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have h2 : Tendsto (fun ε : ℝ => -(c * ε⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp h1
  have h3 : Tendsto (fun ε : ℝ => Real.exp (-(c * ε⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := Real.tendsto_exp_atBot.comp h2
  have h4 := h3.const_mul C
  simpa [neg_div, div_eq_mul_inv] using h4

/-- The time step in the proof of Proposition (prop:ek-global-corner-example): the center equivalent
and the uniform leading equivalent on the fixed neighborhood. -/
theorem time (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (γ lam rstar : ℝ) (hγ : 0
  < γ) (hlam : lam ∈ Ioo (0 : ℝ) 1) (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1) (P :
  GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))) (W Q₀ V₀ : Set
  (GKEK.Phase 1)) (ρ b₁ b₂ b₃ r_q r_p Δ₀ : ℝ) (hW : IsClosed W ∧ GKEK.Phase.mk
  (EuclideanSpace.single 0 1) 0 ∈ interior W) (hGeom : 0 < ρ ∧ Disjoint (Metric.closedBall
  (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ρ) W ∧ (∀ x ∈ Metric.closedBall
  (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ρ, GKEK.ham GKEK.cornerU (GKEK.Phase.mk
  (EuclideanSpace.single 0 (-1)) 0) ≤ GKEK.ham GKEK.cornerU x ∧ (GKEK.ham GKEK.cornerU x =
  GKEK.ham GKEK.cornerU (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) → x = GKEK.Phase.mk
  (EuclideanSpace.single 0 (-1)) 0)) ∧ GKEK.ham GKEK.cornerU (GKEK.Phase.mk
  (EuclideanSpace.single 0 (-1)) 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ (∀ x, dist x (GKEK.Phase.mk
  (EuclideanSpace.single 0 (-1)) 0) = ρ → b₃ < GKEK.ham GKEK.cornerU x) ∧ 0 < r_q ∧ 0 < r_p ∧
  Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) r_q
  r_p ∧ IsOpen Q₀ ∧ IsOpen V₀ ∧ GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∈ V₀ ∧ closure V₀
  ⊆ Q₀ ∧ closure Q₀ ⊆ {x | GKEK.ham GKEK.cornerU x < b₁} ∧ closure Q₀ ⊆ Metric.ball
  (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ρ ∧ Δ₀ = b₁ - sSup (GKEK.ham GKEK.cornerU
  '' Q₀) ∧ 0 < Δ₀ ∧ Disjoint (closure V₀) W) (A B : Set (GKEK.Phase 1)) (hBW : B ⊆ W) (w : ℝ → ℝ
  → ℝ → GKEK.Phase 1 → ℝ) (hU : GKEK.Standing GKEK.cornerU (EuclideanSpace.single 0 (-1))
  (EuclideanSpace.single 0 1)) (hSaddle : GKEK.DiffusiveSaddle hd GKEK.cornerU γ
  (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0 (GKEK.psNormal γ
  (EuclideanSpace.single 0 1)) E P 1 (γ / (1 + γ ^ 2)) rstar IY) (hLevel : GKEK.IsLevel
  GKEK.cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam) (hA :
  GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 (-1)) A ∧ GKEK.DiffPlacement
  GKEK.cornerU 0 P 1 rstar IY A ∧ A ⊆ V₀) (hB : GKEK.IsTerminal GKEK.cornerU lam
  (EuclideanSpace.single 0 1) B ∧ GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY B)
  (hCapacity : (fun ε => (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε).toReal)
  ~[𝓝[>] (0 : ℝ)] fun ε => 2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4)) * ε ^ (5 / 4 :
  ℝ) * Real.exp (-1 / ε)) (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution GKEK.cornerU γ ε B
  k (w ε k)) (hProvider : (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk
  (EuclideanSpace.single 0 (-1)) 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capDiff hd
  GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε ∧ GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ
  ^ 2)) A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0
  (-1)) 0)).toReal) ~[𝓝[>] (0 : ℝ)] fun ε => GKEK.powerNumer GKEK.cornerU
  (EuclideanSpace.single 0 (-1)) (fun _ => 4) (fun _ => 1) ε / (GKEK.capDiff hd GKEK.cornerU
  P 1 (γ / (1 + γ ^ 2)) A B ε).toReal) : ((fun ε => (GKEK.Raw.hitTime (w ε) ((GKEK.Phase.mk
  (EuclideanSpace.single 0 (-1)) 0))).toReal) ~[𝓝[>] (0 : ℝ)] fun ε => γ * Real.Gamma (1 / 4) /
  4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) ∧ ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
  GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (γ * Real.Gamma (1 / 4) /
  4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) - 1| ≤ η := by
  classical
  let xa : GKEK.Phase 1 := GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0
  have hleveling := GKEK.Internal.Examples.Corner.bUniformLeveling
    γ hγ W V₀ Q₀ ρ b₁ b₂ b₃ r_q r_p Δ₀ hW hGeom hd E P rstar IY hSaddle lam hLevel
    A B hA.1 hB.1 hBW w hw
  rcases hGeom with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨hDeltaEq, hrest⟩
  rcases hrest with ⟨hΔ, hVdisj⟩
  let c : ℝ := Δ₀ / 8
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos hΔ (by norm_num)
  have hcΔ : c < Δ₀ / 4 := by
    dsimp [c]
    linarith only [hΔ]
  obtain ⟨C, ε₀, hC, hε₀, hbound⟩ := hleveling c hc hcΔ
  let F : ℝ → ℝ := fun ε =>
    γ * Real.Gamma (1 / 4 : ℝ) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)
  have hcenterFrac :
      (fun ε : ℝ => GKEK.powerNumer GKEK.cornerU
        (EuclideanSpace.single 0 (-1)) (fun _ => 4) (fun _ => 1) ε) ~[𝓝[>] (0 : ℝ)]
        (fun ε => (2 * Real.pi) ^ ((1 : ℝ) / 2) / 2 * ε ^ (3 / 2 : ℝ)) := by
    rw [cornerPowerNumer_eq]
  have hfrac := hcenterFrac.div hCapacity
  have hcenter : (fun ε => (GKEK.Raw.hitTime (w ε) xa).toReal) ~[𝓝[>] (0 : ℝ)] F := by
    have hcenter' := hProvider.2.2.trans hfrac
    simpa only [xa, F] using hcenter'.congr_right (cornerPowerFraction_eq γ hγ)
  have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      GKEK.Raw.hitTime (w ε) x < ⊤ := by
    filter_upwards [hIoo] with ε hε x hx
    obtain ⟨_, _, _, _, hpoint⟩ := hbound ε hε.1 hε.2
    exact (hpoint x hx).1
  have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (GKEK.Raw.hitTime (w ε) xa).toReal := by
    filter_upwards [hIoo] with ε hε
    exact (hbound ε hε.1 hε.2).2.1
  have hsmall : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      C * Real.exp (-c / ε) < η := by
    intro η hη
    exact (cornerExpErrorTendsto C c hc).eventually (Iio_mem_nhds hη)
  have hrelative : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      |(GKEK.Raw.hitTime (w ε) x).toReal /
        (GKEK.Raw.hitTime (w ε) xa).toReal - 1| ≤ η := by
    intro η hη
    filter_upwards [hIoo, hsmall η hη] with ε hε herror x hx
    obtain ⟨_, _, _, _, hpoint⟩ := hbound ε hε.1 hε.2
    exact le_of_lt ((hpoint x hx).2.trans_lt herror)
  have hVB : V₀ ⊆ Bᶜ := by
    intro x hx
    change x ∉ B
    intro hxB
    exact (Set.disjoint_left.mp hVdisj (subset_closure hx) (hBW hxB))
  have huniform := GKEK.Internal.Examples.WellMass.remEkUniform B V₀ hVB xa
    (fun ε x => GKEK.Raw.hitTime (w ε) x) F hfinite hpositive hrelative hcenter
  refine ⟨hcenter, ?_⟩
  intro η hη
  filter_upwards [hfinite, huniform η hη] with ε hfiniteε huniformε x hx
  exact ⟨hfiniteε x hx, huniformε x hx⟩

end GKEK.Internal.Examples.Corner

end
