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
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.CuspSaddleSep
public import GeometricKineticEK.Helper.Assembly.LemEkAveraging
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
public import GeometricKineticEK.Helper.Assembly.EncEkRatioLimit
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Wells.ThmWellMass
public import GeometricKineticEK.Helper.Examples.Cusp.EncCuspSeparablePackage
public import GeometricKineticEK.Helper.Examples.Cusp.ThmEkSeparableAverageToCenter
public import GeometricKineticEK.Helper.Examples.Cusp.ThmEkSeparableCapacitySubstitution
public import GeometricKineticEK.Helper.Examples.Cusp.ThmEkSeparableLevelingNeighborhood

/-!
# Provider for the frozen anchor `GKEK.ek_separable`

The provider proves `GKEK.Internal.ek_separable` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_separable.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

namespace GKEK.Internal

namespace EkSeparableProvider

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

end EkSeparableProvider

open EkSeparableProvider in
/-- **Theorem (thm:ek-separable)** (anchor `GKEK.ek_separable`). This provider uses the
separable cusp package, the leveling neighborhood, the boundary-average identity, and the capacity
substitution. -/
theorem ek_separable (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (B : Set (GKEK.Phase d)) :
    ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), ∀ lam : ℝ, GKEK.IsLevel U qa qb lam →
      GKEK.IsTerminal U lam qb B →
      ∀ γ > 0, GKEK.CuspSaddleSep hd U qa qb →
      ∀ A ⊆ V₀, GKEK.IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => GKEK.wellMass U qa r ε / (GKEK.capCusp hd U A B ε).toReal := by
  by_cases hcommon : ∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B
  · obtain ⟨V₀, hV₀, hbranch⟩ :=
      GKEK.Internal.Examples.Cusp.ekSeparableLevelingNeighborhood hd0 hd U qa qb hU B
    rcases hbranch with hnone | hdata
    · exact False.elim (hnone hcommon)
    · rcases hdata with
        ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, hGeometry, hVlev, hV₀eq, hcallback⟩
      refine ⟨V₀, hV₀, ?_⟩
      intro lam hlevel hB γ hγ hSep A hAV hA w hw
      have hSepOriginal := hSep
      rcases hSep with ⟨Ψ, Hs, a₀, r₀, rs, Y₀, g, G, ω, hSepData⟩
      obtain ⟨geo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsharp, hRzero⟩ :=
        (GKEK.Internal.Examples.Cusp.cuspSepDataEncoding hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g G ω).2.mp
          hSepData
      have hAVlev : A ⊆ Vlev := by
        simpa [hV₀eq] using hAV
      obtain ⟨-, hBcl, hxB, hAB'⟩ :=
        GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
      obtain ⟨-, hABd, -⟩ := hAB' A hA
      have hLevCallback :
          ∀ γ' : ℝ, 0 < γ' → ∀ lam' : ℝ, GKEK.IsLevel U qa qb lam' →
            GKEK.IsTerminal U lam' qb B →
            ∀ hSep' : GKEK.CuspSaddleSep hd U qa qb, ∀ c₀ : ℝ, 0 < c₀ →
              c₀ < Δ₀ / 4 → ∀ w' : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
                (∀ ε > 0, ∀ k > 0,
                  GKEK.IsPenalizedSolution U γ' ε B k (w' ε k)) →
                ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
                  (GKEK.Raw.hitTime (w' ε) (GKEK.Phase.mk qa 0) < ⊤ ∧
                    0 < (GKEK.Raw.hitTime (w' ε) (GKEK.Phase.mk qa 0)).toReal ∧
                    ContinuousOn (fun x => (GKEK.Raw.hitTime (w' ε) x).toReal) Vlev ∧
                    ∀ x ∈ Vlev, GKEK.Raw.hitTime (w' ε) x < ⊤ ∧
                      |(GKEK.Raw.hitTime (w' ε) x).toReal /
                          (GKEK.Raw.hitTime (w' ε) (GKEK.Phase.mk qa 0)).toReal - 1|
                        ≤ C * Real.exp (-c₀ / ε)) := by
        intro γ' hγ' lam' hlevel' hB' hSep' c₀ hc₀ hcΔ w' hw'
        have hSepAssembly : GKEK.Internal.Assembly.SeparableCuspSaddle hd U qa qb :=
          ((GKEK.Internal.Examples.Cusp.cuspSepDataEncoding hd U qa qb
            geo.chart geo.height geo.radius geo.compactRadius geo.saddleRadius geo.transverseDomain
            geo.unstable geo.transverse geo.modulus).1).mp hSep'
        obtain ⟨C', ε₀', hC', hε₀', hflat⟩ := hcallback γ' hγ' lam' hlevel' hB'
          (Or.inr (Or.inl ⟨hd, hSepAssembly⟩)) c₀ hc₀ hcΔ
        exact ⟨C', ε₀', hC', hε₀', hflat w' hw'⟩
      obtain ⟨C, ε₀, hC, hε₀, hmain⟩ :=
        GKEK.Internal.Examples.Cusp.ekSeparableAverageToCenter hd0 U qa qb hU lam γ hlevel hγ
          A B Vlev Q₀ hA hB hAVlev hd ρ b₁ b₂ b₃ rq rp Δ₀ hGeometry hSepOriginal
          (Δ₀ / 8) (by linarith [hGeometry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
          (by linarith [hGeometry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]) hLevCallback w hw
      have hexists : ∀ ε : ℝ, ∃ ηA ηB : Measure (GKEK.Phase d),
          ∀ hε : 0 < ε, ∀ hsmall : ε < ε₀,
            GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧
            0 < (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal ∧
            GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
              (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
            GKEK.Internal.Assembly.sourceCapacityMass A ηA < ⊤ ∧
            0 < (GKEK.Internal.Assembly.sourceCapacityMass A ηA).toReal ∧
            |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
                ∂GKEK.gibbs U ε) /
                ((GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal *
                  (GKEK.Internal.Assembly.sourceCapacityMass A ηA).toReal) - 1|
              ≤ C * Real.exp (-(Δ₀ / 8) / ε) := by
        intro ε
        by_cases hgood : 0 < ε ∧ ε < ε₀
        · rcases hmain ε hgood.1 hgood.2 with
            ⟨hfinite, htime, ηAε, ηBε, hsource, htop, hmassPos, hbound⟩
          exact ⟨ηAε, ηBε,
            fun _ _ => ⟨hfinite, htime, hsource, htop, hmassPos, hbound⟩⟩
        · exact ⟨0, 0, fun hε hsmall => False.elim (hgood ⟨hε, hsmall⟩)⟩
      choose ηA ηB hdata using hexists
      have hsrc : ∀ ε, 0 < ε → ε < ε₀ →
          GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
            (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) := by
        intro ε hε hsmall
        exact (hdata ε hε hsmall).2.2.1
      let T : ℝ → GKEK.Phase d → ℝ := fun ε x =>
        (GKEK.Internal.Assembly.infiniteTimeOccupation
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x).toReal
      have hAvgData : ∀ ε, 0 < ε →
          (∀ x, x ∉ B →
            GKEK.Internal.Assembly.infiniteTimeOccupation
                (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x < ⊤ ∧
              GKEK.Raw.hitTime (fun k t y => w ε k t y) x < ⊤ ∧
              GKEK.Internal.Assembly.infiniteTimeOccupation
                  (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x =
                GKEK.Raw.hitTime (fun k t y => w ε k t y) x ∧
              0 ≤ T ε x ∧
              T ε x = (GKEK.Raw.hitTime (fun k t y => w ε k t y) x).toReal) ∧
            ContinuousOn (T ε) Bᶜ := by
        intro ε hε
        have hwε : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
          intro k hk
          exact hw ε hε k hk
        have havg := GKEK.Internal.Assembly.ekAveragingLemma U qa qb hU γ ε hγ hε
          lam hlevel A B hA hB w hwε
        constructor
        · intro x hx
          simpa only [T] using havg.1 x hx
        · simpa only [T] using havg.2.1
      have hTcont : ∀ ε > 0, ContinuousOn (T ε) Bᶜ := by
        intro ε hε
        exact (hAvgData ε hε).2
      have hTcenter : ∀ ε, 0 < ε →
          T ε (GKEK.Phase.mk qa 0) =
            (GKEK.Raw.hitTime (fun k t y => w ε k t y)
              (GKEK.Phase.mk qa 0)).toReal := by
        intro ε hε
        exact ((hAvgData ε hε).1 _ hxB).2.2.2.2
      obtain ⟨ηA', ηB', hsrc', -, hlim', hev'⟩ :=
        GKEK.Internal.Examples.Cusp.ekSeparableCapacitySubstitution hd U qa qb hU geo hsharp
          lam γ hlevel hγ A B hA hB hRzero
      have hconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
        obtain ⟨c, hc, C, hC⟩ := hU.coercive
        exact ⟨c, max C 0, hc, le_max_right _ _, fun q =>
          by linarith [hC q, le_max_left C 0]⟩
      have hlam : max (U qa) (U qb) < lam ∧
          lam < GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) :=
        ((GKEK.Internal.Assembly.communicationHeight_path_maximum U hU.lip.continuous
          (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)).2.2.2 qa qb lam).mp hlevel
      obtain ⟨rA, hrA, hAball⟩ := terminal_ball hA
      obtain ⟨rB, hrB, hBball⟩ := terminal_ball hB
      obtain ⟨r₀', hr₀, hwm⟩ := (GKEK.Internal.Wells.well_mass_theorem U hU.lip hU.nonneg
        hconf qa qb hU γ lam hγ hlam ⟨A, terminal_closure hd0 hA⟩
        ⟨B, terminal_closure hd0 hB⟩ hABd rA rB hrA hrB hAball hBball hA.2 hB.2).2.2
      let T' : ℝ → GKEK.Phase d → ℝ := fun ε => if ε < ε₀ then T ε else fun _ => 0
      have hT'eq : ∀ ε, 0 < ε → ε < ε₀ → T' ε = T ε :=
        fun ε _ h => by simp [T', h]
      have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
      have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞ := by
        filter_upwards [hIoo] with ε hε
        exact ((hAvgData ε hε.1).1 _ hxB).2.1
      have hcap : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ∞ := by
        filter_upwards [hev'] with ε h
        exact h
      refine ⟨hfinite, hcap, ?_⟩
      filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
      have hmw := hwm r hr
      have hmassEq :
          (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA' ε)).toReal) =ᶠ[𝓝[>] 0]
            fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal := by
        filter_upwards [hIoo] with ε hε
        have hη := source_eq (hsrc ε hε.1 hε.2) (hsrc' ε hε.1)
        rw [hη]
      have hcapEquiv := hlim'.congr_left hmassEq
      have hcapm : Tendsto
          (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
            (GKEK.capCusp hd U A B ε).toReal) (𝓝[>] 0) (𝓝 1) := by
        apply (Asymptotics.isEquivalent_iff_tendsto_one (by
          filter_upwards [hev'] with ε hε
          exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt hε.1) (ne_of_lt hε.2)))).1
        exact hcapEquiv
      have hratio := ratio_tendsto
        (fun ε => ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
          ∂GKEK.gibbs U ε)
        (fun ε => T' ε (GKEK.Phase.mk qa 0))
        (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal)
        (fun ε => (GKEK.capCusp hd U A B ε).toReal)
        (fun ε => GKEK.wellMass U qa r ε) C (Δ₀ / 8) ε₀
        (by linarith [hGeometry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]) hε₀
        (fun ε hε hε' => by
          rcases hdata ε hε hε' with
            ⟨hfinite, hpos, hsource, hmassTop, hmassPos, hbound⟩
          beta_reduce
          rw [hT'eq ε hε hε', hTcenter ε hε]
          have hden : 0 <
              (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                (GKEK.Phase.mk qa 0)).toReal *
                (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal :=
            mul_pos hpos hmassPos
          have hratioRewrite :
              (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
                ∂GKEK.gibbs U ε) /
                  ((GKEK.Raw.hitTime (fun k t y => w ε k t y)
                    (GKEK.Phase.mk qa 0)).toReal *
                    (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) - 1 =
                ((∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
                    ∂GKEK.gibbs U ε) -
                  (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                    (GKEK.Phase.mk qa 0)).toReal *
                    (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) /
                  ((GKEK.Raw.hitTime (fun k t y => w ε k t y)
                    (GKEK.Phase.mk qa 0)).toReal *
                    (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) := by
            rw [div_sub' (ne_of_gt hden), mul_one]
          have hratio' :
              |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
                  ∂GKEK.gibbs U ε) -
                (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                  (GKEK.Phase.mk qa 0)).toReal *
                  (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal| /
                  ((GKEK.Raw.hitTime (fun k t y => w ε k t y)
                    (GKEK.Phase.mk qa 0)).toReal *
                    (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) ≤
              C * Real.exp (-(Δ₀ / 8) / ε) := by
            have hnormalized := hbound
            rw [hratioRewrite] at hnormalized
            simpa only [abs_div, abs_of_pos hden] using hnormalized
          have hbound' :
              |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
                  ∂GKEK.gibbs U ε) -
                (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                  (GKEK.Phase.mk qa 0)).toReal *
                  (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal| ≤
              C * Real.exp (-(Δ₀ / 8) / ε) *
                (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                  (GKEK.Phase.mk qa 0)).toReal *
                  (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal := by
            calc
              _ = (|(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
                    ∂GKEK.gibbs U ε) -
                    (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                      (GKEK.Phase.mk qa 0)).toReal *
                      (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal| /
                    ((GKEK.Raw.hitTime (fun k t y => w ε k t y)
                      (GKEK.Phase.mk qa 0)).toReal *
                      (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal)) *
                    ((GKEK.Raw.hitTime (fun k t y => w ε k t y)
                      (GKEK.Phase.mk qa 0)).toReal *
                      (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) := by
                      field_simp [ne_of_gt hden]
              _ ≤ (C * Real.exp (-(Δ₀ / 8) / ε)) *
                    ((GKEK.Raw.hitTime (fun k t y => w ε k t y)
                      (GKEK.Phase.mk qa 0)).toReal *
                      (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) :=
                    mul_le_mul_of_nonneg_right hratio' hden.le
              _ = _ := by ring
          refine ⟨hpos, hmassPos, ?_⟩
          simpa only [mul_assoc] using hbound') hcapm hmw
      have hTcont' : ∀ ε > 0, ContinuousOn (T' ε) Bᶜ := by
        intro ε hε
        by_cases h : ε < ε₀
        · rw [hT'eq ε hε h]
          exact hTcont ε hε
        · simp only [T', h, ite_false]
          exact continuousOn_const
      have hTident : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          GKEK.Raw.hitTime (fun k t y => w ε k t y) (GKEK.Phase.mk qa 0) < ⊤ ∧
            T' ε (GKEK.Phase.mk qa 0) =
              (GKEK.Raw.hitTime (fun k t y => w ε k t y)
                (GKEK.Phase.mk qa 0)).toReal := by
        filter_upwards [hIoo] with ε hε
        rw [hT'eq ε hε.1 hε.2]
        rcases (hAvgData ε hε.1).1 _ hxB with ⟨-, hfinite, -, -, hident⟩
        exact ⟨hfinite, hident⟩
      have hCcap : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          GKEK.capCusp hd U A B ε < ⊤ ∧ 0 < (GKEK.capCusp hd U A B ε).toReal := by
        filter_upwards [hev'] with ε h
        exact ⟨h.2, ENNReal.toReal_pos (ne_of_gt h.1) (ne_of_lt h.2)⟩
      have hwell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.wellMass U qa r ε := by
        filter_upwards [hmw.eventually_ne one_ne_zero, self_mem_nhdsWithin] with ε h hε
        have hne : GKEK.wellMass U qa r ε ≠ 0 := by
          intro h0
          apply h
          simp [h0]
        exact lt_of_le_of_ne (wellMass_nonneg U qa r ε hε) (Ne.symm hne)
      exact (GKEK.Internal.Assembly.ekRatioLimit U qa qb hU γ r hγ hr.1 B
        hBcl.measurableSet hxB w hw T' hTcont' hTident
        (fun ε => GKEK.capCusp hd U A B ε) hCcap hwell).mp hratio
  · exact ⟨Set.univ, Filter.univ_mem, fun lam hlevel hB => absurd ⟨lam, hlevel, hB⟩ hcommon⟩

end GKEK.Internal

end
