/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticLocalSpecialization
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly
public import GeometricKineticEK.Helper.Examples.WellMass.RemEkUniform

/-! # Uniform quartic time estimate on the certified neighborhood -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Asymptotics Matrix ENNReal

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace GKEK.Internal.Examples.Power

/-- The uniform time step in the proof of Remark (cp:cor:kinetic-quartic), from the frozen quartic
saddle: combine the quartic center asymptotic with uniform exponential leveling on the certified
neighborhood. -/
theorem quarticUniformTime (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (U : GKEK.Pos 1 → ℝ) (γ Λ Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart (1 - 1)) (O : Set (GKEK.Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O) (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O) (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1) (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) (r₀ : ℝ) (hr₀ : 0 < r₀) (hprojection : ∀ s y, (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < r₀ → (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < r₀ → (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O) (qa qb : GKEK.Pos 1) (hU : GKEK.Standing U qa qb) (Qa : ℝ) (hQa : GKEK.QuadMin U qa (Matrix.of fun _ _ => Qa)) (B' : Set (GKEK.Phase 1)) (rs₀ : ℝ) (hrs₀ : 0 < rs₀) (hbridge : 4 * rs₀ < r₀) (C : ℝ) (hC : 0 ≤ C) (hlocal : ∀ rs ∈ Set.Ioc 0 rs₀, GKEK.DiffProfiles U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) r₀ (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 (fun u => C * u ^ (5 / 4 : ℝ)) ∧ GKEK.DiffDefect U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 (fun ε => ε ^ (3 / 4 : ℝ))) (Vq Vgeom V₀ Vlev : Set (GKEK.Phase 1)) (hVq : Vq ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hVgeom : Vgeom ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hV₀open : IsOpen V₀) (hV₀cert : closure V₀ ⊆ Vq ∩ Vgeom ∩ Vlev) (hVlevNhd : Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hVlev : IsOpen Vlev) (hVlevAvoid : Vlev ⊆ B'ᶜ) (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀) (hleveling : ∀ rs ∈ Set.Ioc 0 rs₀, ∀ lam, GKEK.IsLevel U qa qb lam → ∀ (hB : GKEK.IsTerminal U lam qb B'), ∀ z' n' : GKEK.Phase 1, ∀ E' : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1, ∀ P' : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1, ∀ Hs' a' : ℝ, (hS : GKEK.DiffusiveSaddle hd U γ qa qb z' n' E' P' Hs' a' rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E').1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E').2 y < rs})) → ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ Clev ε₀ : ℝ, 0 < Clev ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) → ∀ ε, 0 < ε → ε < ε₀ →
                    let rawT : GKEK.Phase 1 → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (w ε) x
                    let T : GKEK.Phase 1 → ℝ := fun x => (rawT x).toReal
                    rawT (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < T (GKEK.Phase.mk qa 0) ∧ ContinuousOn T Vlev ∧ ∀ x ∈ Vlev, rawT x < ⊤ ∧ |T x / T (GKEK.Phase.mk qa 0) - 1| ≤ Clev * Real.exp (-c₀ / ε)) (hcenterTime : ∀ rs ∈ Set.Ioc 0 rs₀, ∀ (hglobal : GKEK.DiffGlobal U qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1), ∀ lam, GKEK.IsLevel U qa qb lam → ∀ (hB : GKEK.IsTerminal U lam qb B'), GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) B' → ∀ A' ⊆ V₀, GKEK.IsTerminal U lam qa A' → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) A' → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) → (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) * Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε))) : ∀ rs ∈ Set.Ioc 0 rs₀, ∀ lam, GKEK.IsLevel U qa qb lam → ∀ A' ⊆ V₀, GKEK.IsTerminal U lam qa A' → ∀ hB : GKEK.IsTerminal U lam qb B', GKEK.DiffGlobal U qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) A' → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) B' → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) → ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) * Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε)) - 1| ≤ η := by
  classical
  intro rs hrs lam hlevel A' hAsub hA hB hglobal hAplace hBplace w hw
  let z : GKEK.Phase 1 := GKEK.Phase.mk (Ψ.symm 0) 0
  let n : GKEK.Phase 1 := GKEK.psNormal γ (GKEK.psDir Ψ)
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
  let G : EuclideanSpace ℝ (Fin (2 * 1 - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1))) :=
    ({s | g s < 4 * rs}, {y | G y < rs})
  have hProfile : GKEK.DiffProfiles U z P Hs rs I r₀ g G
      (fun u => C * u ^ (5 / 4 : ℝ)) := (hlocal rs hrs).1
  have hDefect : GKEK.DiffDefect U z P Hs I g G
      (fun ε => ε ^ (3 / 4 : ℝ)) := (hlocal rs hrs).2
  have hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs
      (γ / (1 + γ ^ 2)) rs I := by
    apply (GKEK.Internal.Examples.Quadratic.encDiffusiveSaddleAssembly
      hd U γ qa qb z n E P Hs (γ / (1 + γ ^ 2)) rs I).2
    refine ⟨hchart, r₀, g, G, (fun u => C * u ^ (5 / 4 : ℝ)), hProfile, hglobal, ?_⟩
    exact ⟨(fun ε => ε ^ (3 / 4 : ℝ)), hDefect⟩
  have hc₀ : 0 < Δ₀ / 8 := by positivity
  have hc₀lt : Δ₀ / 8 < Δ₀ / 4 := by linarith only [hΔ₀]
  obtain ⟨Clev, ε₀, hClev, hε₀, hlev⟩ :=
    hleveling rs hrs lam hlevel hB z n E P Hs (γ / (1 + γ ^ 2)) hS
      (Δ₀ / 8) hc₀ hc₀lt
  let xₐ : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  let T : ℝ → GKEK.Phase 1 → ℝ≥0∞ := fun ε x => GKEK.Raw.hitTime (w ε) x
  let F : ℝ → ℝ := fun ε =>
    γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) *
      Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε)
  have hcenter : (fun ε => (T ε xₐ).toReal) ~[𝓝[>] (0 : ℝ)] F := by
    simpa only [T, xₐ, F] using
      hcenterTime rs hrs hglobal lam hlevel hB hBplace A' hAsub hA hAplace w hw
  have hlev' := hlev w hw
  have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, T ε x < ⊤ := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hdata := hlev' ε hε.1 hε.2
    rcases hdata with ⟨_, _, _, hpoints⟩
    intro x hx
    exact (hpoints x ((hV₀cert (subset_closure hx)).2)).1
  have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (T ε xₐ).toReal := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hdata := hlev' ε hε.1 hε.2
    exact hdata.2.1
  have hrelative : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      |(T ε x).toReal / (T ε xₐ).toReal - 1| ≤ η := by
    intro η hη
    have hexpArg : Tendsto (fun ε : ℝ => - (Δ₀ / 8) / ε)
        (𝓝[>] (0 : ℝ)) atBot := by
      have harg : Tendsto (fun ε : ℝ => (Δ₀ / 8) / ε)
          (𝓝[>] (0 : ℝ)) atTop := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_nhdsGT_zero.const_mul_atTop hc₀)
      simpa only [Function.comp_def, neg_div] using
          tendsto_neg_atTop_atBot.comp harg
    have hexp : Tendsto (fun ε : ℝ => Real.exp (-(Δ₀ / 8) / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hexpArg
    have hthreshold : 0 < η / Clev := div_pos hη hClev
    have hexpSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.exp (-(Δ₀ / 8) / ε) < η / Clev :=
      hexp.eventually (Iio_mem_nhds hthreshold)
    filter_upwards [hexpSmall, Ioo_mem_nhdsGT hε₀] with ε hsmall hε
    have hdata := hlev' ε hε.1 hε.2
    rcases hdata with ⟨_, _, hcont, hpoints⟩
    have _hcont := hcont
    intro x hx
    have hbound := (hpoints x ((hV₀cert (subset_closure hx)).2)).2
    have hstrict : Clev * Real.exp (-(Δ₀ / 8) / ε) < η := by
      calc
        Clev * Real.exp (-(Δ₀ / 8) / ε) < Clev * (η / Clev) :=
          mul_lt_mul_of_pos_left hsmall hClev
        _ = η := by field_simp
    exact le_of_lt (hbound.trans_lt hstrict)
  have hV₀B : V₀ ⊆ B'ᶜ := by
    intro x hx
    exact hVlevAvoid (hV₀cert (subset_closure hx)).2
  intro η hη
  have hratio := GKEK.Internal.Examples.WellMass.remEkUniform
    B' V₀ hV₀B xₐ T F hfinite hpositive hrelative hcenter η hη
  filter_upwards [hfinite, hratio] with ε hfiniteε hratioε
  intro x hx
  exact ⟨hfiniteε x hx, hratioε x hx⟩

end GKEK.Internal.Examples.Power

end
