/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentHalfGaussian
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentProjectDivergence
public import GeometricKineticEK.Helper.Cusp.ShEqConfigurationFlux
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenNormalField

/-!
# Configuration current, divergence and cut flux (Lemma (sh:lem:current))

For every `ε > 0` the configuration current `j_ε` of the selected forward potential is continuous
and integrable, obeys `‖j_ε q‖ ≤ k_ε exp (-U q / ε)`, has projected divergence
`div_q j_ε = (π_q)_# μ_A - (π_q)_# μ_B`, and its oriented flux through every admissible finite-area
cut equals the real boundary source mass `c_ε` and is at most `k_ε ∫_{∂O} exp (-U/ε) dσ`.

All clauses refer to one family of four finite equilibrium measures. The measures are those of
equation (sh:eq:configuration-flux); the projected divergence of the project divergence step in the
proof of Lemma (sh:lem:current) is applied to the same forward pair, so no identification of
independent source pairs is needed. The flux clauses are stated for every outward unit normal field
of the cut, which is justified by the pointwise uniqueness of the chart normal on the boundary. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cusp

/-- The outward unit normal of a `C¹` cut is determined on the boundary: every field satisfying
`CuspOutwardUnitNormal` agrees on `frontier O` with the normal field chosen by a step in the proof
of the divergence theorem on one-sided C¹ domains. -/
private theorem cuspLemCurrentNormal_eq {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (O : Set (Pos d)) (ν ν₀ : Pos d → Pos d)
    (hν : CuspOutwardUnitNormal O hd ν)
    (hν₀ : ∀ x ∈ frontier O, ‖ν₀ x‖ = 1 ∧
      ∀ (Ψ : Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
        (h : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (V : Set (Pos d)),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν₀ x = ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2 ((1 : ℝ),
            -gradient h (WithLp.ofLp (Ψ x)).2))) :
    ∀ x ∈ frontier O, ν x = ν₀ x := by
  intro x hx
  obtain ⟨Ψ, h', hh', V, hV, hchart, hνx⟩ := hν x hx
  rw [(hν₀ x hx).2 Ψ h' V hV hh' hchart, hνx]
  have hnorm : ∀ v : GKEK.Chart (d - 1), ‖Ψ.linear.symm v‖ = ‖v‖ := fun v =>
    Ψ.linearIsometryEquiv.symm.norm_map v
  rw [hnorm]
  rfl

/-- Any two outward unit normal fields of the same `C¹` cut agree on its boundary. -/
private theorem cuspLemCurrentNormal_unique {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (O : Set (Pos d))
    (hC1 : GKEK.IsC1Domain O hd) (ν ν' : Pos d → Pos d)
    (hν : CuspOutwardUnitNormal O hd ν) (hν' : CuspOutwardUnitNormal O hd ν') :
    ∀ x ∈ frontier O, ν x = ν' x := by
  obtain ⟨ν₀, hν₀⟩ := GKEK.Internal.Std.gaussGreenNormalField hd O hC1
  intro x hx
  rw [cuspLemCurrentNormal_eq hd O ν ν₀ hν hν₀ x hx,
    cuspLemCurrentNormal_eq hd O ν' ν₀ hν' hν₀ x hx]

/-- The oriented flux through a cut does not depend on the choice of the outward unit normal
field. -/
private theorem cuspLemCurrentFlux_congr {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (O : Set (Pos d))
    (hC1 : GKEK.IsC1Domain O hd) (j ν ν' : Pos d → Pos d)
    (hν : CuspOutwardUnitNormal O hd ν) (hν' : CuspOutwardUnitNormal O hd ν') :
    ∫ q in frontier O, inner ℝ (j q) (ν q) ∂μHE[d - 1] =
      ∫ q in frontier O, inner ℝ (j q) (ν' q) ∂μHE[d - 1] := by
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun q hq => ?_
  rw [cuspLemCurrentNormal_unique hd O hC1 ν ν' hν hν' q hq]

/-- Lemma (sh:lem:current): for every `ε > 0` there are four finite equilibrium measures
`μA, μB, ηA, ηB` of the forward and adjoint boundary sources, with the common mass
`sourceCapacityMass A ηA = μA (frontier A) < ⊤`, such that the selected forward potential `h` is
continuous with values in `[0, 1]`, the configuration current `j_ε` is continuous, integrable and
bounded by `k_ε exp (-U/ε)`, its projected divergence is `(π_q)_# μA - (π_q)_# μB`, and for every
open one-sided `C¹` cut `O` separating the projected terminals with finite weighted area and every
outward unit normal `ν` of `O`, the real boundary source mass `c_ε` equals the flux
`∫_{∂O} ⟨j_ε, ν⟩ dσ` and is at most `k_ε ∫_{∂O} exp (-U/ε) dσ`. -/
theorem cuspCurrentLemma {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (lam γ ε : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let j := (cuspCurrentData U ε h).current
    ∃ μA μB ηA ηB : Measure (Phase d), IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧
      IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧
      μA ((frontier A)ᶜ) = 0 ∧ ηA ((frontier A)ᶜ) = 0 ∧
      μB ((frontier B)ᶜ) = 0 ∧ ηB ((frontier B)ᶜ) = 0 ∧
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
          (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
            (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
          (∫ x, φ x ∂ηA) - ∫ x, φ x ∂ηB) ∧
      GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) ∧
      GKEK.Internal.Assembly.sourceCapacityMass A ηA < ⊤ ∧
      (∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
        -∫ q, inner ℝ (j q) (gradient f q) ∂volume =
          (∫ q, f q ∂(Measure.map Phase.q μA)) - ∫ q, f q ∂(Measure.map Phase.q μB)) ∧
      Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      Continuous j ∧ Integrable j volume ∧
      (∀ q, ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε)) ∧
      ∀ O, IsOpen O → GKEK.IsC1Domain O hd → GKEK.projQ A ⊆ O →
        GKEK.projQ B ⊆ (closure O)ᶜ →
        (∫⁻ q in frontier O, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] <
          (⊤ : ENNReal)) →
        ∀ ν, CuspOutwardUnitNormal O hd ν →
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) =
            ∫ q in frontier O, inner ℝ (j q) (ν q) ∂μHE[d - 1] ∧
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) ≤
            (cuspCurrentData U ε h).prefactor *
              ∫ q in frontier O, Real.exp (-U q / ε) ∂μHE[d - 1] := by
  intro h j
  obtain ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hadj, hmass, hmasslt, hhcont, hh01, hflux⟩ :=
    cuspConfigurationFluxIdentity hd U qa qb hstand lam γ ε hlevel hγ hε A B hA hB hAB
  have hhalf := cuspCurrentHalfGaussian U qa qb hstand lam γ ε hlevel A B hA hB hAB hγ hε
  have hdiv := cuspProjectEquilibriumDivergence U qa qb hstand lam γ ε hlevel hγ hε A B hA hB
    hAB μA μB hμAfin hμBfin hμAsupp hμBsupp hforward
  refine ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hηAsupp, hμBsupp, hηBsupp,
    hforward, hadj.2.2.2.2.2.1, hmass, hmasslt, hdiv, hhcont, hh01, hhalf.2.2.2.1,
    hhalf.2.2.2.2.1, hhalf.2.2.2.2.2, ?_⟩
  intro O hO hC1 hAO hBO hfin ν hν
  obtain ⟨ν₁, hν₁, hid, hbound⟩ := hflux O hO hC1 hAO hBO hfin
  refine ⟨?_, hbound⟩
  rw [hid]
  exact cuspLemCurrentFlux_congr hd O hC1 j ν₁ ν hν₁ hν

end GKEK.Internal.Cusp

end
