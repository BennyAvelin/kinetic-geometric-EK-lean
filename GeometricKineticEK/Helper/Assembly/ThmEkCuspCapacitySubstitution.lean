/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Cusp.ShCorLinear
public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Cusp capacity substitution (proof of Theorem (thm:ek-cusp))

 (proof of Theorem (thm:ek-cusp), Section (sec:ek-proof)).

A frozen `CuspSaddle` unpacks, by Corollary (sh:cor:linear), into a geometry-and-separation package
with the original force data, and the same corollary applied to that package gives the selected
adjoint source measures `ηA, ηB`, the finiteness of `sourceCapacityMass A (ηA ε)` and the two limits
`sourceCapacityMass A (ηA ε) / ofReal (scale ε) → 1` and `capCusp hd U A B ε / ofReal (scale ε) → 1`
(`scale = cuspCapacityScale`). Both limits being `1 ∈ (0, ⊤)`, the scale is eventually positive, so
both quantities are eventually positive and finite and their real ratio tends to `1`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace GKEK.Internal.Assembly

/-- If `m / s → 1` and `c / s → 1` in `ℝ≥0∞` with `s` finite, then eventually `m` and `c` are
positive and finite, and `m.toReal / c.toReal → 1`. -/
private theorem ratio_tendsto_of_div_tendsto {l : Filter ℝ} (m c s : ℝ → ℝ≥0∞)
    (hs : ∀ ε, s ε < ⊤) (hm : Tendsto (fun ε => m ε / s ε) l (𝓝 1))
    (hc : Tendsto (fun ε => c ε / s ε) l (𝓝 1)) :
    Tendsto (fun ε => (m ε).toReal / (c ε).toReal) l (𝓝 1) ∧
      ∀ᶠ ε in l, 0 < (m ε).toReal ∧ 0 < (c ε).toReal ∧ m ε < ⊤ ∧ c ε < ⊤ := by
  have hIoo : Ioo (0 : ℝ≥0∞) ⊤ ∈ 𝓝 (1 : ℝ≥0∞) := Ioo_mem_nhds one_pos ENNReal.one_lt_top
  have key : ∀ x : ℝ → ℝ≥0∞, Tendsto (fun ε => x ε / s ε) l (𝓝 1) →
      ∀ᶠ ε in l, 0 < (x ε).toReal ∧ x ε < ⊤ ∧ 0 < (s ε).toReal := by
    intro x hx
    filter_upwards [hx.eventually hIoo] with ε hε
    have hs0 : s ε ≠ 0 := by
      intro h0
      rcases eq_or_ne (x ε) 0 with hx0 | hx0
      · simp [h0, hx0] at hε
      · simp [h0, ENNReal.div_zero hx0] at hε
    have hsne : s ε ≠ ⊤ := (hs ε).ne
    have hmul : x ε / s ε * s ε = x ε := ENNReal.div_mul_cancel hs0 hsne
    have hxt : x ε ≠ ⊤ := by
      rw [← hmul]; exact ENNReal.mul_ne_top hε.2.ne hsne
    have hx0 : x ε ≠ 0 := by
      rw [← hmul]; exact mul_ne_zero hε.1.ne' hs0
    exact ⟨ENNReal.toReal_pos hx0 hxt, hxt.lt_top, ENNReal.toReal_pos hs0 hsne⟩
  have hm' := key m hm
  have hc' := key c hc
  refine ⟨?_, ?_⟩
  · have hmR : Tendsto (fun ε => (m ε / s ε).toReal) l (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm
    have hcR : Tendsto (fun ε => (c ε / s ε).toReal) l (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hc
    have := hmR.div hcR one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [hm', hc'] with ε h1 h2
    simp only [Pi.div_apply, ENNReal.toReal_div]
    rw [div_div_div_cancel_right₀ h1.2.2.ne']
  · filter_upwards [hm', hc'] with ε h1 h2
    exact ⟨h1.1, h2.1, h1.2.1, h2.2.1⟩

/-- The capacity substitution step in the proof of Theorem (thm:ek-cusp): for the frozen cusp saddle
and the common-level terminals `A`, `B`, one family of selected adjoint boundary sources `ηA, ηB`
satisfies `sourceCapacityMass A (ηA ε) ∼ capCusp hd U A B ε` as `ε ↓ 0`, and both are eventually
positive and finite. -/
theorem cuspCapacitySubstitution {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hSaddle : GKEK.CuspSaddle hd U qa qb) :
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
      (∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧
      Filter.Tendsto (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
        (GKEK.capCusp hd U A B ε).toReal) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 < (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal ∧
        0 < (GKEK.capCusp hd U A B ε).toReal ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ ∧
        GKEK.capCusp hd U A B ε < ⊤ := by
  have hdisj : Disjoint A B :=
    ((terminalDisjointness U qa qb hU lam hlevel B hB).2.2.2 A hA).2.1
  have hcor := GKEK.Internal.Cusp.cuspLinearCorollary hd U qa qb hU
  obtain ⟨geo, geom, orig, -, hchart, hheight, hradius, hdom, hunst, htrans, hsharp, hforce⟩ :=
    hcor.2 hSaddle
  have hprof := (hforce 1 (by simp)).2
  have hlin := fun σ hσ => (hforce σ hσ).1
  have hlin' : ∀ σ ∈ ({-1, 1} : Set ℝ),
      ∀ᵐ z ∂(volume.restrict (Ioo 0 orig.a₁ ×ˢ geo.transverseDomain)),
        |deriv (fun t => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
          geo.unstable geo.transverse (σ * t) z.2) z.1| ≤
            orig.C * (z.1 + Real.sqrt (geo.transverse z.2)) ∧
        ‖gradient (fun y => GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
          geo.unstable geo.transverse (σ * z.1) y) z.2‖ ≤ orig.C * z.1 := by
    intro σ hσ
    rw [hdom, hchart, hheight, hunst, htrans]
    exact hlin σ hσ
  have hprof' : ∀ σ ∈ ({-1, 1} : Set ℝ),
      (∫⁻ t in Ioc 0 orig.a₁,
        (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) < (⊤ : ℝ≥0∞) ∧
      Filter.Tendsto (fun δ => geo.unstable (σ * δ) /
        GKEK.Internal.Cusp.cuspProfileAction (fun t => geo.unstable (σ * t)) δ *
          ∫ t in Ioc 0 δ, t / geo.unstable (σ * t) ∂volume)
        (nhdsWithin 0 (Ioo 0 orig.a₁)) (nhds 0) := by
    intro σ hσ
    rw [hunst]
    exact hprof σ hσ
  obtain ⟨-, μA, μB, ηA, ηB, hsrc, -, hmA, hcA, -⟩ :=
    hcor.1 geo hsharp lam γ hlevel hγ A B hA hB hdisj orig.a₁ orig.C orig.a₁_pos
      (hradius ▸ orig.a₁_lt) orig.C_nonneg hlin' hprof'
  obtain ⟨hlim, hev⟩ := ratio_tendsto_of_div_tendsto
    (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    (fun ε => GKEK.capCusp hd U A B ε)
    (fun ε => ENNReal.ofReal (GKEK.Internal.Cusp.cuspCapacityScale geo.height geo.saddleRadius ε
      geo.transverse)) (fun _ => ENNReal.ofReal_lt_top) hmA hcA
  refine ⟨ηA, ηB, fun ε hε => ?_, hlim, hev⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hadj, -⟩ := hsrc ε hε
  exact hadj

end GKEK.Internal.Assembly

end
