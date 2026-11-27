/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Helper.Assembly.EqEkAverageToCenter
public import GeometricKineticEK.Helper.Assembly.ThmEkDiffusiveCapacitySubstitution
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
public import GeometricKineticEK.Helper.Assembly.EncEkRatioLimit
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Wells.ThmWellMass

/-!
# Provider for the frozen anchor `GKEK.ek_diffusive`

Provider module of `GeometricKineticEK/Frozen/Thm/ek_diffusive.lean` (author approval 2026-11-19).
It installs the theorem `GKEK.Internal.ek_diffusive` with exactly the anchor's type (Theorem
(thm:ek-diffusive)). The anchor's proof body is `by exact GKEK.Internal.ek_diffusive`. This module
never imports the anchor.

Proof route: the neighborhood `V₀` and the boundary-average identity come from equation
(eq:ek-average-to-center); the capacity from the capacity substitution step in the proof of Theorem
(thm:ek-diffusive); the well mass from Theorem (thm:well-mass); the three ratios are combined and
converted to the frozen `~`-statement by the conversion of the ratio limit to asymptotic equivalence
along the right filter. The helper lemmas below are copied from the private helpers of the provider
`GeometricKineticEK/Frozen/Thm/Provider/ek_cusp.lean` (same repository, same author). -/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal

namespace GKEK.Internal

namespace EkDiffusiveProvider

variable {d : ℕ}

/-- A terminal ellipsoid contains a ball around its center. Adapted from the private lemma
`averageToCenterTerminalBall` of `GeometricKineticEK/Helper/Assembly/EqEkAverageToCenter.lean`. -/
private theorem terminal_ball {U : GKEK.Pos d → ℝ} {lam : ℝ} {q : GKEK.Pos d}
    {A : Set (GKEK.Phase d)} (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (GKEK.Phase.mk q 0) r ⊆ A := by
  obtain ⟨θ, r, hθ, hr, rfl⟩ := hA.1
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous
      (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous
      (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hp.add (hq'.const_smul θ)
  have hF : Continuous F := by
    dsimp [F]
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  have hopen : IsOpen {x | F x < r ^ 2} := isOpen_lt hF continuous_const
  have hcenter : GKEK.Phase.mk q 0 ∈ {x | F x < r ^ 2} := by
    change F (GKEK.Phase.mk q 0) < r ^ 2
    simpa [F, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using sq_pos_of_pos hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen _ hcenter
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  change F x ≤ r ^ 2
  exact le_of_lt (hball hx)

/-- A terminal ellipsoid is a bounded Lipschitz domain closure. -/
private theorem terminal_closure (hd0 : 0 < d) {U : GKEK.Pos d → ℝ} {lam : ℝ}
    {q : GKEK.Pos d} {A : Set (GKEK.Phase d)} (hA : GKEK.IsTerminal U lam q A) :
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
  obtain ⟨θ, r, hθ, hr, rfl⟩ := hA.1
  exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd0 q θ r hθ hr

/-- Two adjoint boundary sources for the same potential have the same first measure. -/
private theorem source_eq {U : GKEK.Pos d → ℝ} {γ ε : ℝ} {A B : Set (GKEK.Phase d)}
    {h : GKEK.Phase d → ℝ} {ηA ηB ηA' ηB' : Measure (GKEK.Phase d)}
    (h₁ : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B h ηA ηB)
    (h₂ : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B h ηA' ηB') :
    ηA = ηA' :=
  (h₂.2.2.2.2.2.2 ηA ηB h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.2.1).1

/-- The exponentially small relative error tends to zero. -/
private theorem tendsto_exp_error (C c₀ : ℝ) (hc₀ : 0 < c₀) :
    Tendsto (fun ε : ℝ => C * Real.exp (-c₀ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => c₀ * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc₀
  have h2 : Tendsto (fun ε : ℝ => -(c₀ * ε⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp h1
  have h3 : Tendsto (fun ε : ℝ => Real.exp (-(c₀ * ε⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 := h3.const_mul C
  simpa [neg_div, div_eq_mul_inv] using h4

/-- Combination of the three asymptotic ratios: the boundary-average error, the capacity
substitution and the well mass give `T / (W / cap) → 1`. -/
private theorem ratio_tendsto (I Tc m cap W : ℝ → ℝ) (C c₀ ε₀ : ℝ) (hc₀ : 0 < c₀)
    (hε₀ : 0 < ε₀)
    (hlev : ∀ ε, 0 < ε → ε < ε₀ →
      0 < Tc ε ∧ 0 < m ε ∧ |I ε - Tc ε * m ε| ≤ C * Real.exp (-c₀ / ε) * Tc ε * m ε)
    (hcap : Tendsto (fun ε => m ε / cap ε) (𝓝[>] 0) (𝓝 1))
    (hW : Tendsto (fun ε => I ε / W ε) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ε => Tc ε / (W ε / cap ε)) (𝓝[>] 0) (𝓝 1) := by
  have hI : Tendsto (fun ε => I ε / (Tc ε * m ε)) (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_exp_error C c₀ hc₀)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    obtain ⟨hT, hm, hb⟩ := hlev ε hε.1 hε.2
    have hpos : 0 < Tc ε * m ε := mul_pos hT hm
    rw [Real.dist_eq, show I ε / (Tc ε * m ε) - 1 = (I ε - Tc ε * m ε) / (Tc ε * m ε) by
      field_simp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← mul_assoc]
    exact hb
  have e1 : Tendsto (fun ε => (I ε / (Tc ε * m ε))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using hI.inv₀ one_ne_zero
  have e2 : Tendsto (fun ε => (m ε / cap ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using hcap.inv₀ one_ne_zero
  have hprod := (e1.mul hW).mul e2
  rw [mul_one, one_mul] at hprod
  refine hprod.congr' ?_
  have hI0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I ε / (Tc ε * m ε) ≠ 0 :=
    hI.eventually_ne one_ne_zero
  have hW0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I ε / W ε ≠ 0 := hW.eventually_ne one_ne_zero
  have hc0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε / cap ε ≠ 0 := hcap.eventually_ne one_ne_zero
  filter_upwards [Ioo_mem_nhdsGT hε₀, hI0, hW0, hc0] with ε hε h1 h2 h3
  obtain ⟨hT, hm, -⟩ := hlev ε hε.1 hε.2
  have hI' : I ε ≠ 0 := by
    intro h; apply h1; simp [h]
  have hW' : W ε ≠ 0 := by
    intro h; apply h2; simp [h]
  have hc' : cap ε ≠ 0 := by
    intro h; apply h3; simp [h]
  field_simp

/-- The well mass is nonnegative at positive temperature. -/
private theorem wellMass_nonneg (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d) (r ε : ℝ) (hε : 0 < ε) :
    0 ≤ GKEK.wellMass U qa r ε := by
  unfold GKEK.wellMass
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

end EkDiffusiveProvider

open EkDiffusiveProvider in
/-- **Theorem (thm:ek-diffusive)** (anchor `GKEK.ek_diffusive`). This is the provider for the frozen
`GKEK.ek_diffusive` anchor. The neighborhood `V₀` is the one of equation (eq:ek-average-to-center),
selected from `U` and `B` alone. -/
theorem ek_diffusive (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (B : Set (GKEK.Phase d)) :
    ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), ∀ lam : ℝ, GKEK.IsLevel U qa qb lam →
      GKEK.IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
        (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, GKEK.ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, GKEK.IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, GKEK.ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < GKEK.capDiff hd U P Hs a A B ε ∧ GKEK.capDiff hd U P Hs a A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => GKEK.wellMass U qa r ε / (GKEK.capDiff hd U P Hs a A B ε).toReal := by
  by_cases hcommon : ∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B
  swap
  · exact ⟨Set.univ, Filter.univ_mem, fun lam hl hB => absurd ⟨lam, hl, hB⟩ hcommon⟩
  obtain ⟨V₀, ρ, b₁, b₂, b₃, rq, rp, Δ₀, Q₀, hVo, hxV, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hΔ, hall⟩ := GKEK.Internal.Assembly.averageToCenter hd0 U qa qb hU B hcommon
  refine ⟨V₀, hVo.mem_nhds hxV, ?_⟩
  intro lam hlevel hB γ hγ z n E P Hs a rs IY hSaddle hBN hBH A hAV hA hAN hAH w hw
  obtain ⟨C, ε₀, hC, hε₀, hmain⟩ := hall γ hγ lam hlevel hB
    (Or.inr (Or.inr ⟨hd, z, n, E, P, Hs, a, rs, IY, hSaddle⟩)) (Δ₀ / 8)
    (by linarith) (by linarith)
  obtain ⟨ηA, ηB, hsrc, hfin⟩ := hmain A hA hAV w hw
  obtain ⟨-, hBcl, hxB, hAB'⟩ :=
    GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  obtain ⟨-, hABd, -⟩ := hAB' A hA
  have hPlacement : Disjoint (A ∪ B)
      (closure ((fun c => z + P c) ''
        GKEK.Internal.Assembly.chartPairSet (IY.1 ×ˢ IY.2))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs :=
    ⟨Set.disjoint_union_left.mpr ⟨hAN, hBN⟩, fun x hx => hx.elim (hAH x) (hBH x)⟩
  obtain ⟨ηA', ηB', hsrc', hlim', hev'⟩ :=
    GKEK.Internal.Assembly.diffusiveCapacitySubstitution hd U qa qb γ hγ z n E P Hs a rs IY hU
      lam hlevel A B hA hB hSaddle _ rfl hPlacement
  choose! T hT using hfin
  have hconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC⟩ := hU.coercive
    exact ⟨c, max C 0, hc, le_max_right _ _, fun q => by linarith [hC q, le_max_left C 0]⟩
  have hlam : max (U qa) (U qb) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) :=
    ((GKEK.Internal.Assembly.communicationHeight_path_maximum U hU.lip.continuous
      (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)).2.2.2 qa qb lam).mp hlevel
  obtain ⟨rA, hrA, hAball⟩ := terminal_ball hA
  obtain ⟨rB, hrB, hBball⟩ := terminal_ball hB
  obtain ⟨r₀, hr₀, hwm⟩ := (GKEK.Internal.Wells.well_mass_theorem U hU.lip hU.nonneg hconf qa qb
    hU γ lam hγ hlam ⟨A, terminal_closure hd0 hA⟩ ⟨B, terminal_closure hd0 hB⟩ hABd rA rB hrA
    hrB hAball hBball hA.2 hB.2).2.2
  let T' : ℝ → GKEK.Phase d → ℝ := fun ε => if ε < ε₀ then T ε else fun _ => 0
  have hT'eq : ∀ ε, 0 < ε → ε < ε₀ → T' ε = T ε := fun ε _ h => by simp [T', h]
  have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞ := by
    filter_upwards [hIoo] with ε hε
    exact ((hT ε hε.1 hε.2).2.1 _ hxB).1
  have hcap : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.capDiff hd U P Hs a A B ε ∧ GKEK.capDiff hd U P Hs a A B ε < ∞ := by
    filter_upwards [hev'] with ε h
    exact ENNReal.toReal_pos_iff.mp h.2.1
  refine ⟨hfinite, hcap, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
  have hmw := hwm r hr
  have hcapm : Tendsto (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
      (GKEK.capDiff hd U P Hs a A B ε).toReal) (𝓝[>] 0) (𝓝 1) := by
    refine hlim'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [source_eq (hsrc ε hε).1 (hsrc' ε hε)]
  have hratio := ratio_tendsto
    (fun ε => ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x ∂GKEK.gibbs U ε)
    (fun ε => T' ε (GKEK.Phase.mk qa 0))
    (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal)
    (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal) (fun ε => GKEK.wellMass U qa r ε) C
    (Δ₀ / 8) ε₀ (by linarith) hε₀ (fun ε hε hε' => by
      obtain ⟨-, -, hpos, -, -, hbound⟩ := hT ε hε hε'
      have hm : 0 < (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal := by
        have := (hsrc ε hε).1.1
        exact ENNReal.toReal_pos (hsrc ε hε).2.ne' (measure_ne_top _ _)
      beta_reduce
      rw [hT'eq ε hε hε']
      exact ⟨hpos, hm, hbound⟩) hcapm hmw
  have hTcont : ∀ ε > 0, ContinuousOn (T' ε) Bᶜ := by
    intro ε hε
    by_cases h : ε < ε₀
    · rw [hT'eq ε hε h]
      exact (hT ε hε h).1
    · simp only [T', h, ite_false]
      exact continuousOn_const
  have hTident : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.Raw.hitTime (fun k t y => w ε k t y) (GKEK.Phase.mk qa 0) < ⊤ ∧
      T' ε (GKEK.Phase.mk qa 0) =
        (GKEK.Raw.hitTime (fun k t y => w ε k t y) (GKEK.Phase.mk qa 0)).toReal := by
    filter_upwards [hIoo] with ε hε
    rw [hT'eq ε hε.1 hε.2]
    exact (hT ε hε.1 hε.2).2.1 _ hxB
  have hCcap : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.capDiff hd U P Hs a A B ε < ⊤ ∧ 0 < (GKEK.capDiff hd U P Hs a A B ε).toReal := by
    filter_upwards [hev'] with ε h
    exact ⟨h.2.2.2, h.2.1⟩
  have hwell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.wellMass U qa r ε := by
    filter_upwards [hmw.eventually_ne one_ne_zero, self_mem_nhdsWithin] with ε h hε
    have hne : GKEK.wellMass U qa r ε ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    exact lt_of_le_of_ne (wellMass_nonneg U qa r ε hε) (Ne.symm hne)
  exact (GKEK.Internal.Assembly.ekRatioLimit U qa qb hU γ r hγ hr.1 B hBcl.measurableSet hxB w hw
    T' hTcont hTident (fun ε => GKEK.capDiff hd U P Hs a A B ε) hCcap hwell).mp hratio

end GKEK.Internal
