/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Assembly.EqEkSources
public import GeometricKineticEK.Helper.Assembly.EqEkSourceMass
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentHalfGaussian
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentProjectDivergence

/-!
# Pointwise current bound and projected divergence (equation (sh:eq:current-bound))

For the selected forward potential `h`, the configuration current `j_ε` obeys
`‖j_ε q‖ ≤ k_ε exp (-U q / ε)` at every `q` and has projected divergence
`div_q j_ε = (π_q)_# μ_A - (π_q)_# μ_B` in distributions, where `μ_A, μ_B` are the forward boundary
source measures of the equilibrium equation, together with the adjoint source pair with the same
boundary source mass. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cusp

variable {d : ℕ}

/-- A tilted ellipsoid contains a phase-space ball around its centre `(q, 0)` (copy of the private
lemma of the half gaussian step in the proof of Lemma (sh:lem:current)). -/
private theorem cuspBoundTiltedEllipsoidBall (q : Pos d) (θ r : ℝ)
    (hθ : 0 < θ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  refine ⟨r / (4 * (1 + θ)), div_pos hr (by positivity), ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hmk : x - Phase.mk q 0 = Phase.mk (x.q - q) x.p := by
    apply (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).injective
    ext <;> simp [Phase.q, Phase.p, Phase.mk]
  have hnormSq : ‖x - Phase.mk q 0‖ ^ 2 = ‖x.q - q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    rw [hmk, WithLp.prod_norm_sq_eq_of_L2]
    simp [Phase.mk]
  have hqSq : ‖x.q - q‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    rw [hnormSq]
    exact le_add_of_nonneg_right (sq_nonneg ‖x.p‖)
  have hpSq : ‖x.p‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 := by
    rw [hnormSq]
    exact le_add_of_nonneg_left (sq_nonneg ‖x.q - q‖)
  have hq : ‖x.q - q‖ ≤ ‖x - Phase.mk q 0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hqSq
  have hp : ‖x.p‖ ≤ ‖x - Phase.mk q 0‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpSq
  have hpt : ‖x.p + θ • (x.q - q)‖ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + θ * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
      _ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := by nlinarith
  have hnonneg : 0 ≤ ‖x - Phase.mk q 0‖ := norm_nonneg _
  have hsum : ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2 := by
    have hscale' : ‖x - Phase.mk q 0‖ * (4 * (1 + θ)) < r :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + θ))).mp hx
    have hscale : (4 * (1 + θ)) * ‖x - Phase.mk q 0‖ < r := by nlinarith
    have hdist : ‖x - Phase.mk q 0‖ < r / 4 := by nlinarith
    have hqsmall : ‖x.q - q‖ < r / 4 := lt_of_le_of_lt hq hdist
    have hptsmall : ‖x.p + θ • (x.q - q)‖ < r / 4 := by
      calc
        ‖x.p + θ • (x.q - q)‖ ≤ (1 + θ) * ‖x - Phase.mk q 0‖ := hpt
        _ < r / 4 := by nlinarith
    have hqSq' : ‖x.q - q‖ ^ 2 < (r / 4) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hqsmall
    have hptSq' : ‖x.p + θ • (x.q - q)‖ ^ 2 < (r / 4) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hptsmall
    nlinarith
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2
  exact le_of_lt hsum

/-- Data of a terminal needed to invoke equation (eq:ek-sources): bounded Lipschitz domain closure
and an interior ball around the centre. -/
private theorem cuspBoundTerminalData {U : Pos d → ℝ} {lam : ℝ} {q₀ : Pos d}
    {A : Set (Phase d)} (hd : 1 ≤ d) (hA : GKEK.IsTerminal U lam q₀ A) :
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A ∧
      A ⊆ GKEK.well U lam (Phase.mk q₀ 0) ∧
      ∃ r > 0, Metric.ball (Phase.mk q₀ 0) r ⊆ A := by
  obtain ⟨⟨θ, r, hθ, hr, hAeq⟩, hwell⟩ := hA
  refine ⟨?_, hwell, ?_⟩
  · rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd q₀ θ r hθ hr
  · obtain ⟨ρ, hρ, hball⟩ := cuspBoundTiltedEllipsoidBall q₀ θ r hθ hr
    exact ⟨ρ, hρ, by rw [hAeq]; exact hball⟩

/-- Equation (sh:eq:current-bound): for every `ε > 0`, the configuration current `j_ε` of the
selected forward potential obeys `‖j_ε q‖ ≤ k_ε exp (-U q / ε)` at every `q`, and its distributional
divergence is `(π_q)_# μ_A - (π_q)_# μ_B`. The forward boundary measures `μ_A, μ_B` come with the
adjoint pair `η_A, η_B` of equation (eq:ek-sources) (`IsAdjointBoundarySource`), and the common
boundary source mass `sourceCapacityMass A ηA = μA (frontier A)` of equation (eq:ek-source-mass). -/
theorem cuspCurrentBoundAndDivergence {d : ℕ} (U : Pos d → ℝ) (qa qb : Pos d)
    (hstand : GKEK.Standing U qa qb) (lam γ ε : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let j := (cuspCurrentData U ε h).current
    ∃ μA μB ηA ηB : Measure (Phase d), IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧
      IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧
      μA ((frontier A)ᶜ) = 0 ∧ μB ((frontier B)ᶜ) = 0 ∧
      ηA ((frontier A)ᶜ) = 0 ∧ ηB ((frontier B)ᶜ) = 0 ∧
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
          (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) ∧
      (∀ q, ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε)) ∧
      ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
        -∫ q, inner ℝ (j q) (gradient f q) ∂volume =
          (∫ q, f q ∂(Measure.map Phase.q μA)) - ∫ q, f q ∂(Measure.map Phase.q μB) := by
  intro h j
  have hstand' := hstand
  obtain ⟨hUlip, hU0, hUconf, hqab, hminima⟩ := hstand
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      exact absurd (Subsingleton.elim qa qb) hqab
    · exact hd0
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q | IsLocalMin U q}
    rw [hminima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q | IsLocalMin U q}
    rw [hminima]
    simp
  have hmin : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hminima]
      exact hq
    simpa [Set.mem_insert_iff] using hq'
  obtain ⟨hAcl, hAwell, hAball⟩ := cuspBoundTerminalData hd hA
  obtain ⟨hBcl, hBwell, hBball⟩ := cuspBoundTerminalData hd hB
  obtain ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hsrc, -⟩ :=
    GKEK.Internal.Assembly.ekSources hd U qa qb hqaMin hqbMin hqab hmin hUlip hU0 hUconf γ ε
      hγ hε lam hlevel A B hAcl hBcl hAB hAwell hBwell hAball hBball
  have hadjoint := hsrc.2.2.2.2.2.1
  have hmass : GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) :=
    GKEK.Internal.Assembly.sourceMassCommon U qa qb hstand' γ ε hγ hε lam hlevel A B hAcl hBcl
      hAB hAwell hBwell hAball hBball μA μB ηA ηB ⟨hμAfin, hμBfin, hηAfin, hηBfin⟩
      ⟨hμAsupp, hηAsupp, hμBsupp, hηBsupp⟩ hforward hadjoint
  have hbound := (cuspCurrentHalfGaussian U qa qb hstand' lam γ ε hlevel A B hA hB hAB hγ
    hε).2.2.2.2.2
  have hdiv := cuspProjectEquilibriumDivergence U qa qb hstand' lam γ ε hlevel hγ hε A B hA hB
    hAB μA μB hμAfin hμBfin hμAsupp hμBsupp hforward
  exact ⟨μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
    hforward, hsrc, hmass, hbound, hdiv⟩

end GKEK.Internal.Cusp
