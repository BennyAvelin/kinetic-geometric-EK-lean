/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightSublevelSides
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightAxisConnection

/-! # Admissibility of the canonical cut -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

/-! ### Proof helpers -/

private theorem cuspProjectedEllipsoid_eq_closedBall {d : ℕ}
    (q₀ : Pos d) (θ r : ℝ) (hr : 0 < r) :
    GKEK.projQ (GKEK.tiltedEllipsoid q₀ θ r) = Metric.closedBall q₀ r := by
  ext q
  change (∃ x ∈ GKEK.tiltedEllipsoid q₀ θ r, x.q = q) ↔ q ∈ Metric.closedBall q₀ r
  constructor
  · rintro ⟨x, hx, hxq⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hqSq : ‖x.q - q₀‖ ^ 2 ≤ r ^ 2 := by
      change ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2 ≤ r ^ 2 at hx
      nlinarith [sq_nonneg ‖x.p + θ • (x.q - q₀)‖]
    have hqNorm : ‖x.q - q₀‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr.le).mp hqSq
    simpa [hxq] using hqNorm
  · intro hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    refine ⟨Phase.mk q (-θ • (q - q₀)), ?_, ?_⟩
    · change ‖(Phase.mk q (-θ • (q - q₀))).q - q₀‖ ^ 2 +
        ‖(Phase.mk q (-θ • (q - q₀))).p + θ • ((Phase.mk q (-θ • (q - q₀))).q - q₀)‖ ^ 2 ≤ r ^ 2
      have hcancel : -θ • (q - q₀) + θ • (q - q₀) = 0 := by module
      simp only [Phase.q, Phase.p, Phase.mk, WithLp.ofLp_toLp]
      rw [hcancel]
      have hqSq : ‖q - q₀‖ ^ 2 ≤ r ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hq
      rw [norm_zero]
      norm_num
      exact hqSq
    · simp [Phase.q, Phase.mk]

private theorem cuspTerminalProjectionCompact {d : ℕ} {U : Pos d → ℝ} {lam : ℝ}
    (q₀ : Pos d) (A : Set (Phase d)) (hA : GKEK.IsTerminal U lam q₀ A) :
    IsCompact (GKEK.projQ A) := by
  rcases hA.1 with ⟨θ, r, _, hr, hEq⟩
  rw [hEq, cuspProjectedEllipsoid_eq_closedBall q₀ θ r hr]
  exact isCompact_closedBall q₀ r

private theorem cuspTerminalProjInside {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlamHeight : lam < geo.height)
    (hlevel : GKEK.IsLevel U qa qb lam) (A : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) :
    GKEK.projQ A ⊆ geo.separatingDomain := by
  let t : ℝ := (lam + geo.height) / 2
  have hlamt : lam < t := by
    dsimp [t]
    linarith
  have htheight : t < geo.height := by
    dsimp [t]
    linarith
  have hqaLevel : ham U (Phase.mk qa 0) < t := by
    have hUqa : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
    have hham : ham U (Phase.mk qa 0) = U qa := by
      simp [GKEK.ham, Phase.q, Phase.p, Phase.mk]
    rw [hham]
    exact lt_trans hUqa hlamt
  have hsub := GKEK.Internal.Cusp.cuspSublevelSides hd U qa qb geo hstand
  have hside := hsub.2.1 t (le_of_lt htheight) (Phase.mk qa 0) hqaLevel
  have hAcomp : GKEK.well U lam (Phase.mk qa 0) ⊆
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qa 0) := by
    dsimp [GKEK.well]
    apply connectedComponentIn_mono
    intro x hx
    change ham U x ≤ lam at hx
    exact lt_of_le_of_lt hx hlamt
  intro q hq
  rcases hq with ⟨x, hxA, hxq⟩
  have hxcomp := hAcomp (hA.2 hxA)
  have hqaComp : Phase.mk qa 0 ∈
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qa 0) :=
    mem_connectedComponentIn hqaLevel
  rcases hside with hinside | houtside
  · rw [← hxq]
    exact hinside.1 hxcomp
  · have hqaOut : (Phase.mk qa 0).q ∉ closure geo.separatingDomain := houtside.1 hqaComp
    have hqaclos : (Phase.mk qa 0).q ∈ closure geo.separatingDomain := by
      simpa [Phase.q, Phase.mk] using subset_closure geo.qa_inside
    exact (hqaOut hqaclos).elim

private theorem cuspTerminalProjOutsideClosure {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlamHeight : lam < geo.height)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (Phase d))
    (hB : GKEK.IsTerminal U lam qb B) :
    GKEK.projQ B ⊆ (closure geo.separatingDomain)ᶜ := by
  let t : ℝ := (lam + geo.height) / 2
  have hlamt : lam < t := by
    dsimp [t]
    linarith
  have htheight : t < geo.height := by
    dsimp [t]
    linarith
  have hqbLevel : ham U (Phase.mk qb 0) < t := by
    have hUqb : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
    have hham : ham U (Phase.mk qb 0) = U qb := by
      simp [GKEK.ham, Phase.q, Phase.p, Phase.mk]
    rw [hham]
    exact lt_trans hUqb hlamt
  have hsub := GKEK.Internal.Cusp.cuspSublevelSides hd U qa qb geo hstand
  have hside := hsub.2.1 t (le_of_lt htheight) (Phase.mk qb 0) hqbLevel
  have hBcomp : GKEK.well U lam (Phase.mk qb 0) ⊆
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qb 0) := by
    dsimp [GKEK.well]
    apply connectedComponentIn_mono
    intro x hx
    change ham U x ≤ lam at hx
    exact lt_of_le_of_lt hx hlamt
  intro q hq
  rcases hq with ⟨x, hxB, hxq⟩
  have hxcomp := hBcomp (hB.2 hxB)
  have hqbComp : Phase.mk qb 0 ∈
      connectedComponentIn {x : Phase d | ham U x < t} (Phase.mk qb 0) :=
    mem_connectedComponentIn hqbLevel
  rcases hside with hinside | houtside
  · have hqbIn : (Phase.mk qb 0).q ∈ geo.separatingDomain := hinside.1 hqbComp
    exact (geo.qb_outside (subset_closure hqbIn)).elim
  · rw [← hxq]
    exact houtside.1 hxcomp

private theorem cuspCompactPositiveInfDist {α : Type*} [PseudoMetricSpace α]
    {K S : Set α} (hK : IsCompact K) (hS : S.Nonempty) (hSclosed : IsClosed S)
    (hseparated : ∀ x ∈ K, x ∉ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, r ≤ Metric.infDist x S := by
  have hdistcont : Continuous (fun x => Metric.infDist x S) := Metric.continuous_infDist_pt S
  have hpos : ∀ x ∈ K, 0 < Metric.infDist x S := by
    intro x hx
    have hxnotclosure : x ∉ closure S := by
      rw [hSclosed.closure_eq]
      exact hseparated x hx
    exact (Metric.infDist_pos_iff_notMem_closure hS).mp hxnotclosure
  exact hK.exists_forall_le' hdistcont.continuousOn (a := 0) hpos

private theorem cuspCanonicalCutAreaFinite {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε ≤ geo.areaScale) :
    ∫⁻ q in frontier geo.separatingDomain,
      ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤ := by
  have hinv : 1 / geo.areaScale ≤ 1 / ε :=
    one_div_le_one_div_of_le hε hεscale
  have hinv' : geo.areaScale⁻¹ ≤ ε⁻¹ := by simpa [one_div] using hinv
  have hkernel (q : Pos d) : -U q / ε ≤ -U q / geo.areaScale := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left hinv' (by linarith [hstand.nonneg q])
  calc
    ∫⁻ q in frontier geo.separatingDomain,
        ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]
      ≤ ∫⁻ q in frontier geo.separatingDomain,
          ENNReal.ofReal (Real.exp (-U q / geo.areaScale)) ∂μHE[d - 1] := by
            apply lintegral_mono
            intro q
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hkernel q))
    _ < ⊤ := by simpa using geo.separating_area

/-- The cut admissibility step in the proof of Remark (sh:rem:saddle-height): the canonical
separator is a configuration cut, its Gibbs surface area is finite up to `geo.areaScale`, and both
projected terminals have positive distance from it. -/
theorem cuspCanonicalCutAdmissibility {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) (lam : ℝ) (hlam : lam < geo.height)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hlevel : GKEK.IsLevel U qa qb lam)
    (_hAB : Disjoint A B) :
    frontier geo.separatingDomain ∈ GKEK.configCuts hd U A B ∧
      (∀ ε, 0 < ε → ε ≤ geo.areaScale →
        ∫⁻ q in frontier geo.separatingDomain,
          ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) ∧
      (∃ rA, 0 < rA ∧ ∀ q ∈ GKEK.projQ A,
        rA ≤ Metric.infDist q (frontier geo.separatingDomain)) ∧
      (∃ rB, 0 < rB ∧ ∀ q ∈ GKEK.projQ B,
        rB ≤ Metric.infDist q (frontier geo.separatingDomain)) := by
  have hsub := GKEK.Internal.Cusp.cuspSublevelSides hd U qa qb geo hstand
  have haxis := GKEK.Internal.Cusp.cuspAxisConnection hd U qa qb geo hstand
  obtain ⟨_, _, _, σ, hσ₀, hσ₁, _⟩ := haxis
  have hfrontierNonempty : (frontier geo.separatingDomain).Nonempty := by
    obtain ⟨t, ht, _⟩ := hsub.2.2.2 σ hσ₀ hσ₁
    exact ⟨(σ t).q, ht⟩
  have hAinside := cuspTerminalProjInside hd U qa qb geo hstand lam hlam hlevel A hA
  have hBoutside :=
    cuspTerminalProjOutsideClosure hd U qa qb geo hstand lam hlam hlevel B hB
  have hsepA : ∀ q ∈ GKEK.projQ A, q ∉ frontier geo.separatingDomain := by
    intro q hq hfront
    have hmem : q ∈ geo.separatingDomain ∩ frontier geo.separatingDomain :=
      ⟨hAinside hq, hfront⟩
    have hempty : geo.separatingDomain ∩ frontier geo.separatingDomain = ∅ :=
      geo.separating_c1.1.inter_frontier_eq
    rw [hempty] at hmem
    exact hmem.elim
  have hsepB : ∀ q ∈ GKEK.projQ B, q ∉ frontier geo.separatingDomain := by
    intro q hq hfront
    exact hBoutside hq (frontier_subset_closure hfront)
  obtain ⟨rA, hrA, hdistA⟩ :=
    cuspCompactPositiveInfDist (cuspTerminalProjectionCompact qa A hA)
      hfrontierNonempty isClosed_frontier hsepA
  obtain ⟨rB, hrB, hdistB⟩ :=
    cuspCompactPositiveInfDist (cuspTerminalProjectionCompact qb B hB)
      hfrontierNonempty isClosed_frontier hsepB
  have hcut : frontier geo.separatingDomain ∈ GKEK.configCuts hd U A B := by
    change ∃ O : Set (Pos d), frontier geo.separatingDomain = frontier O ∧
      GKEK.IsC1Domain O hd ∧ GKEK.projQ A ⊆ O ∧
      GKEK.projQ B ⊆ (closure O)ᶜ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫⁻ q in frontier geo.separatingDomain,
          ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ∞
    refine ⟨geo.separatingDomain, rfl, geo.separating_c1, hAinside, hBoutside, ?_⟩
    have hscale : Ioo (0 : ℝ) geo.areaScale ∈ 𝓝[>] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio geo.areaScale, isOpen_Iio.mem_nhds geo.areaScale_pos, ?_⟩
      intro ε hε
      exact ⟨hε.2, hε.1⟩
    filter_upwards [hscale] with ε hε
    exact cuspCanonicalCutAreaFinite geo hstand ε hε.1 (le_of_lt hε.2)
  refine ⟨hcut, ?_, ⟨rA, hrA, hdistA⟩, ⟨rB, hrB, hdistB⟩⟩
  intro ε hε hεscale
  exact cuspCanonicalCutAreaFinite geo hstand ε hε hεscale

end GKEK.Internal.Cusp

end
