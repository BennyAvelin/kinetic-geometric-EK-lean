/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Cusp.ShCorSplit

/-!
# Capacity substitution at a separable cusp

The capacity substitution step in the proof of Theorem (thm:ek-separable). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics

namespace GKEK.Internal.Examples.Cusp

/-- If two ENNReal quantities have ratio tending to one against a common finite scale, their
real-valued ratio tends to one, and both quantities are eventually positive and finite. -/
private theorem separableCapacityRatioTendstoOfDivTendsto {l : Filter ℝ}
    (m c s : ℝ → ℝ≥0∞) (hs : ∀ ε, s ε < ⊤)
    (hm : Tendsto (fun ε => m ε / s ε) l (𝓝 1))
    (hc : Tendsto (fun ε => c ε / s ε) l (𝓝 1)) :
    Tendsto (fun ε => (m ε).toReal / (c ε).toReal) l (𝓝 1) ∧
      ∀ᶠ ε in l,
        0 < (m ε).toReal ∧ 0 < (c ε).toReal ∧ m ε < ⊤ ∧ c ε < ⊤ := by
  have hIoo : Ioo (0 : ℝ≥0∞) ⊤ ∈ 𝓝 (1 : ℝ≥0∞) :=
    Ioo_mem_nhds one_pos ENNReal.one_lt_top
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
      rw [← hmul]
      exact ENNReal.mul_ne_top hε.2.ne hsne
    have hx0 : x ε ≠ 0 := by
      rw [← hmul]
      exact mul_ne_zero hε.1.ne' hs0
    exact ⟨ENNReal.toReal_pos hx0 hxt, hxt.lt_top,
      ENNReal.toReal_pos hs0 hsne⟩
  have hm' := key m hm
  have hc' := key c hc
  refine ⟨?_, ?_⟩
  · have hmR : Tendsto (fun ε => (m ε / s ε).toReal) l (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm
    have hcR : Tendsto (fun ε => (c ε / s ε).toReal) l (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hc
    have hratio := hmR.div hcR one_ne_zero
    rw [div_one] at hratio
    refine hratio.congr' ?_
    filter_upwards [hm', hc'] with ε hmε hcε
    simp only [Pi.div_apply, ENNReal.toReal_div]
    rw [div_div_div_cancel_right₀ hmε.2.2.ne']
  · filter_upwards [hm', hc'] with ε hmε hcε
    exact ⟨hmε.1, hcε.1, hmε.2.1, hcε.2.1⟩

/-- The capacity substitution step in the proof of Theorem (thm:ek-separable): one fixed adjoint
boundary-source pair has source mass asymptotic to the separable cusp capacity, which is eventually
positive and finite. -/
theorem ekSeparableCapacitySubstitution {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb)
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable)
    (lam γ : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hRzero : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse s y = 0) :
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
      (∀ ε > 0, GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧
      (∀ ε > 0, GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
      ((fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => (GKEK.capCusp hd U A B ε).toReal)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ⊤ := by
  obtain ⟨ηA, ηB, hsource, hfinite, hmass, hcapacity, -⟩ :=
    GKEK.Internal.Examples.Cusp.cuspSplit hd U qa qb hU geo hsharp lam γ hlevel hγ
      A B hA hB hRzero
  let scale : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal
    (GKEK.Internal.Cusp.cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse)
  have hscale : ∀ ε, scale ε < ⊤ := fun _ => ENNReal.ofReal_lt_top
  obtain ⟨hratio, hpositive⟩ := separableCapacityRatioTendstoOfDivTendsto
    (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    (fun ε => GKEK.capCusp hd U A B ε) scale hscale
    (by simpa [scale] using hmass) (by simpa [scale] using hcapacity)
  have hequiv :
      (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => (GKEK.capCusp hd U A B ε).toReal) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (by
        filter_upwards [hpositive] with ε hε
        exact ne_of_gt hε.2.1)).2 hratio
  refine ⟨ηA, ηB, hsource, hfinite, hequiv, ?_⟩
  filter_upwards [hpositive] with ε hε
  exact ENNReal.toReal_pos_iff.mp hε.2.1

end GKEK.Internal.Examples.Cusp

end
