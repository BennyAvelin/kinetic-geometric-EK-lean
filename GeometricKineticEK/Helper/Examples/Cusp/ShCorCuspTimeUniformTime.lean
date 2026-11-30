/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeCenterTime
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeCommonNeighborhood
public import GeometricKineticEK.Helper.Examples.Cusp.EncCuspSeparablePackage
public import GeometricKineticEK.Helper.Examples.WellMass.RemEkUniform

/-! # Uniform time at a separable quadratic cusp -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Cusp

set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- The uniform time step in the proof of Corollary (sh:cor:cusp-time) and the frozen uniform-time
conjunct in `GeometricKineticEK/Frozen/Thm/ek_cusp_quadratic.lean`. Transfer the relative leveling
estimate to the fixed center equivalent on `V₀`. -/
theorem cuspTimeUniform {d : ℕ} (hd0 : 0 < d) (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa) (B Vquad Vlev V₀ : Set (GKEK.Phase d)) (hVquad : Vquad ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hV₀quad : V₀ ⊆ Vquad) (hV₀lev : V₀ ⊆ Vlev) (hVB : V₀ ⊆ Bᶜ) (ρ b₁ b₂ b₃ rq rp : ℝ) (Q₀ : Set (GKEK.Phase d)) (Δ₀ : ℝ) (hGeometry : 0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧ (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ, GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧ (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) → x = GKEK.Phase.mk qa 0)) ∧ GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk qa 0 ∈ Vlev ∧ closure Vlev ⊆ Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧ Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀) (hLevCallback : ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ (_hcase : (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1, GKEK.CuspSaddle hdP U qa qb) ∨ (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1, GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨ ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1, ∃ z n : GKEK.Phase d, ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d, ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d, ∃ Hs a rs : ℝ, ∃ I : (Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))), GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I), ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → ∀ ε, 0 < ε → ε < ε₀ → (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal ∧ ContinuousOn (fun x => (GKEK.Raw.hitTime (w ε) x).toReal) Vlev ∧ ∀ x ∈ Vlev, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal - 1| ≤ C * Real.exp (-c₀ / ε))) (lam γ : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (hB : GKEK.IsTerminal U lam qb B) (hγ : 0 < γ) (hSaddle : GKEK.CuspSaddleSep hd U qa qb) (c₀ : ℝ) (hc₀ : 0 < c₀) (hcΔ : c₀ < Δ₀ / 4) (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) (Hs a₀ r₀ rs : ℝ) (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))) (g ω : ℝ → ℝ) (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (hQp : Qp.PosDef) (hSep : GKEK.CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g (GKEK.quadForm Qp) ω) (hExact : ∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀, U (Ψ.symm (WithLp.toLp 2 (s, y))) = Hs - g s + GKEK.quadForm Qp y) (A : Set (GKEK.Phase d)) (hAV₀ : A ⊆ V₀) (hA : GKEK.IsTerminal U lam qa A) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ) (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) (hCenter : ((fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) * Real.exp ((Hs - U qa) / ε)))) : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (2 * Real.pi * Real.sqrt (Qp.det / Qa.det) * Real.exp ((Hs - U qa) / ε)) - 1| ≤ η := by
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  have hcase :
      (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
        GKEK.CuspSaddle hdP U qa qb) ∨
      (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
        GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨
      ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1,
        ∃ z n : GKEK.Phase d,
        ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
        ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
        ∃ Hs a rs : ℝ, ∃ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))),
          GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I := by
    exact Or.inr (Or.inl ⟨hd,
      (GKEK.Internal.Examples.Cusp.cuspSepDataEncoding hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g
        (GKEK.quadForm Qp) ω).1.mp hSaddle⟩)
  obtain ⟨C, ε₀, hC, hε₀, hmain⟩ :=
    hLevCallback γ hγ lam hlevel hB hcase c₀ hc₀ hcΔ
  have hmain := hmain w hw
  have hsmall : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      C * Real.exp (-c₀ / ε) < η := by
    intro η hη
    have h1 : Tendsto (fun ε : ℝ => c₀ * ε⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hc₀
    have h2 : Tendsto (fun ε : ℝ => -(c₀ * ε⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have h3 : Tendsto (fun ε : ℝ => Real.exp (-(c₀ * ε⁻¹)))
        (𝓝[>] 0) (𝓝 0) := Real.tendsto_exp_atBot.comp h2
    have h4 := h3.const_mul C
    have h5 : Tendsto (fun ε : ℝ => C * Real.exp (-c₀ / ε))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [neg_div, div_eq_mul_inv] using h4
    exact h5.eventually (Iio_mem_nhds hη)
  have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      GKEK.Raw.hitTime (w ε) x < ⊤ := by
    filter_upwards [hIoo] with ε hε x hx
    obtain ⟨_, _, _, hpoint⟩ := hmain ε hε.1 hε.2
    exact (hpoint x (hV₀lev hx)).1
  have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (GKEK.Raw.hitTime (w ε) xa).toReal := by
    filter_upwards [hIoo] with ε hε
    exact (hmain ε hε.1 hε.2).2.1
  have hrelative : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      |(GKEK.Raw.hitTime (w ε) x).toReal /
          (GKEK.Raw.hitTime (w ε) xa).toReal - 1| ≤ η := by
    intro η hη
    filter_upwards [hIoo, hsmall η hη] with ε hε herror x hx
    obtain ⟨_, _, _, hpoint⟩ := hmain ε hε.1 hε.2
    exact le_trans (hpoint x (hV₀lev hx)).2 herror.le
  have hCenter' :
      (fun ε => (GKEK.Raw.hitTime (w ε) xa).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
          Real.exp ((Hs - U qa) / ε)) := by
    simpa only [xa] using hCenter
  have huniform := GKEK.Internal.Examples.WellMass.remEkUniform B V₀ hVB xa
    (fun ε x => GKEK.Raw.hitTime (w ε) x)
    (fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
      Real.exp ((Hs - U qa) / ε))
    hfinite hpositive hrelative hCenter'
  intro η hη
  filter_upwards [hfinite, huniform η hη] with ε hfiniteε huniformε x hx
  exact ⟨hfiniteε x hx, huniformε x hx⟩

end GKEK.Internal.Examples.Cusp

end
