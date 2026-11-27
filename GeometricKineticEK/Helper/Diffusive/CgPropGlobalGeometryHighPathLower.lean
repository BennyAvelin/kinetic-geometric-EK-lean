/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Chart
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-! # Uniform lower bound for high paths -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace GKEK.Internal.Diffusive

private theorem globalHighPath_hamLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) :
    LocallyLipschitz (GKEK.ham U) := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hUlip.comp hqLip).add hkineticLip

private theorem globalHighPath_hamContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) :=
  (globalHighPath_hamLocallyLipschitz U hUlip).continuous

private theorem globalHighPath_compactSublevel {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hcoercive : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (T : ℝ) : IsCompact {x : GKEK.Phase d | GKEK.ham U x ≤ T} := by
  obtain ⟨c, hc, C, hconf⟩ := hcoercive
  have hcont := globalHighPath_hamContinuous U hUlip
  have hclosed : IsClosed {x : GKEK.Phase d | GKEK.ham U x ≤ T} :=
    isClosed_le hcont continuous_const
  let Rq : ℝ := Real.sqrt (max 0 ((T + C) / c))
  let Rp : ℝ := Real.sqrt (max 0 (2 * T))
  have hRq : 0 ≤ Rq := Real.sqrt_nonneg _
  have hRp : 0 ≤ Rp := Real.sqrt_nonneg _
  have hbounded : Bornology.IsBounded {x : GKEK.Phase d | GKEK.ham U x ≤ T} := by
    apply (Metric.isBounded_iff_subset_closedBall (0 : GKEK.Phase d)).2
    refine ⟨Rq + Rp, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hqconf := hconf x.q
    have hqSq : ‖x.q‖ ^ 2 ≤ max 0 ((T + C) / c) := by
      have hle : c * ‖x.q‖ ^ 2 ≤ T + C := by
        dsimp [GKEK.ham] at hx
        have hkin : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
        nlinarith [hUnonneg x.q, hqconf]
      have hdiv : ‖x.q‖ ^ 2 ≤ (T + C) / c :=
        (le_div_iff₀ hc).2 (by simpa [mul_comm] using hle)
      exact hdiv.trans (le_max_right _ _)
    have hpSq : ‖x.p‖ ^ 2 ≤ max 0 (2 * T) := by
      have hle : ‖x.p‖ ^ 2 ≤ 2 * T := by
        dsimp [GKEK.ham] at hx
        nlinarith [hUnonneg x.q]
      exact hle.trans (le_max_right _ _)
    have hRqSq : Rq ^ 2 = max 0 ((T + C) / c) := by
      dsimp [Rq]
      exact Real.sq_sqrt (le_max_left 0 _)
    have hRpSq : Rp ^ 2 = max 0 (2 * T) := by
      dsimp [Rp]
      exact Real.sq_sqrt (le_max_left 0 _)
    have hq : ‖x.q‖ ≤ Rq :=
      (sq_le_sq₀ (norm_nonneg _) hRq).mp (hRqSq ▸ hqSq)
    have hp : ‖x.p‖ ≤ Rp :=
      (sq_le_sq₀ (norm_nonneg _) hRp).mp (hRpSq ▸ hpSq)
    have hnormsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
    have hnorm : ‖x‖ ≤ Rq + Rp := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hRq hRp)).mp
      rw [hnormsq]
      have hcross : ‖x.q‖ * ‖x.p‖ ≤ Rq * Rp := calc
        ‖x.q‖ * ‖x.p‖ ≤ Rq * ‖x.p‖ :=
          mul_le_mul_of_nonneg_right hq (norm_nonneg _)
        _ ≤ Rq * Rp := mul_le_mul_of_nonneg_left hp hRq
      nlinarith
    exact hnorm
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩

private theorem globalHighPath_clamp_mem (t : ℝ) :
    max 0 (min t 1) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

set_option maxHeartbeats 400000 in
-- The fixed compact-band crossing argument combines several finite-dimensional integral bounds.
/-- The high path lower step in the proof of Proposition (cg:prop:global-geometry): every connecting
absolutely continuous path that reaches the upper energy band has a uniform weighted length
contribution across the intervening compact band. -/
theorem globalHighPathLower {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (A B : Set (GKEK.Phase d)) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar rstar : ℝ) (hrstar : 0 < rstar)
    (hStart : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε, 0 < ε → ∀ sigma : ℝ → GKEK.Phase d,
      AbsolutelyContinuousOnInterval sigma 0 1 → sigma 0 ∈ A → sigma 1 ∈ B →
      (∃ t ∈ Set.Icc (0 : ℝ) 1, Hstar + rstar / 4 ≤ GKEK.ham U (sigma t)) →
      c * Real.exp ((Hstar + rstar / 8) / ε) ≤
        ∫ t in Set.Icc (0 : ℝ) 1,
          Real.exp (GKEK.ham U (sigma t) / ε) * ‖P.symm (deriv sigma t)‖ := by
  classical
  let low : ℝ := Hstar + rstar / 8
  let high : ℝ := Hstar + rstar / 4
  let K : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ high}
  have hhamLip := globalHighPath_hamLocallyLipschitz U hStanding.lip
  have hhamCont := hhamLip.continuous
  have hKcompact : IsCompact K := by
    exact globalHighPath_compactSublevel U hStanding.lip hStanding.nonneg
      hStanding.coercive high
  obtain ⟨Kham, hKham⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact
      hhamLip.locallyLipschitzOn
  let c : ℝ := rstar / (8 * ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1))
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro ε hε sigma hσ hσ0 hσ1 hReached
  let F : ℝ → ℝ := fun t => GKEK.ham U (sigma t)
  have hFcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hσCont : ContinuousOn sigma (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hσ.continuousOn
    exact hhamCont.continuousOn.comp hσCont (by intro t ht; exact Set.mem_univ _)
  let cl : ℝ → ℝ := fun t => max 0 (min t 1)
  have hclCont : Continuous cl := by fun_prop
  let Fext : ℝ → ℝ := fun t => F (cl t)
  have hFextCont : Continuous Fext := by
    have hcomp : ContinuousOn (fun t => F (cl t)) univ := by
      exact hFcont.comp hclCont.continuousOn (by
        intro t ht
        exact globalHighPath_clamp_mem t)
    exact continuousOn_univ.mp hcomp
  have hcl0 : cl 0 = 0 := by simp [cl]
  have hclEq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cl t = t := by
    simp [cl, ht.1, ht.2]
  obtain ⟨tHit, htHit, hFHit⟩ := hReached
  have htNonneg : 0 ≤ tHit := htHit.1
  have htLeOne : tHit ≤ 1 := htHit.2
  have hstartLow : Fext 0 < low := by
    have h0 := hStart (sigma 0) (Or.inl hσ0)
    dsimp [Fext, F, low]
    rw [hcl0]
    dsimp [GKEK.ham] at h0 ⊢
    nlinarith [hrstar]
  have hhitHigh : high ≤ Fext tHit := by
    change high ≤ F (cl tHit)
    rw [hclEq htHit]
    simpa [F, high] using hFHit
  have hhighCross : ∃ s ∈ Icc (0 : ℝ) tHit, Fext s = high := by
    have hlowltHigh : low < high := by
      dsimp [low, high]
      linarith [hrstar]
    have hstartHigh : Fext 0 ≤ high := le_of_lt (hstartLow.trans hlowltHigh)
    have hval : high ∈ Icc (Fext 0) (Fext tHit) := ⟨hstartHigh, hhitHigh⟩
    obtain ⟨s, hs, hFs⟩ :=
      (intermediate_value_Icc htNonneg hFextCont.continuousOn) hval
    exact ⟨s, hs, hFs⟩
  let SHigh : Set ℝ := Icc (0 : ℝ) tHit ∩ {s | Fext s = high}
  have hSHighCompact : IsCompact SHigh := by
    apply isCompact_Icc.inter_right
    exact isClosed_eq hFextCont continuous_const
  have hSHighNonempty : SHigh.Nonempty := by
    rcases hhighCross with ⟨s, hs, hFs⟩
    exact ⟨s, hs, hFs⟩
  obtain ⟨tHi, htHiMem, htHiMin⟩ :=
    hSHighCompact.exists_isMinOn hSHighNonempty continuousOn_id
  have htHi : tHi ∈ Icc (0 : ℝ) tHit := htHiMem.1
  have hFHi : Fext tHi = high := htHiMem.2
  have hlowCross : ∃ s ∈ Icc (0 : ℝ) tHi, Fext s = low := by
    have hFHiIcc : low ∈ Icc (Fext 0) (Fext tHi) := by
      constructor
      · linarith [hstartLow]
      · rw [hFHi]
        dsimp [low, high]
        linarith [hrstar]
    obtain ⟨s, hs, hFs⟩ :=
      (intermediate_value_Icc htHi.1 hFextCont.continuousOn) hFHiIcc
    exact ⟨s, hs, hFs⟩
  let SLow : Set ℝ := Icc (0 : ℝ) tHi ∩ {s | Fext s = low}
  have hSLowCompact : IsCompact SLow := by
    apply isCompact_Icc.inter_right
    exact isClosed_eq hFextCont continuous_const
  have hSLowNonempty : SLow.Nonempty := by
    rcases hlowCross with ⟨s, hs, hFs⟩
    exact ⟨s, hs, hFs⟩
  obtain ⟨tLo, htLoMem, htLoMax⟩ :=
    hSLowCompact.exists_isMaxOn hSLowNonempty continuousOn_id
  have htLo : tLo ∈ Icc (0 : ℝ) tHi := htLoMem.1
  have hFLo : Fext tLo = low := htLoMem.2
  have hLoLtHi : tLo < tHi := by
    by_contra hnot
    have hle : tHi ≤ tLo := not_lt.mp hnot
    have heq : tLo = tHi := le_antisymm htLo.2 hle
    rw [heq, hFHi] at hFLo
    dsimp [low, high] at hFLo
    linarith [hrstar]
  have hHiLeHit : tHi ≤ tHit := htHi.2
  have hLoNonneg : 0 ≤ tLo := htLo.1
  have hHiLeOne : tHi ≤ 1 := le_trans hHiLeHit htLeOne
  have hCrossIcc : Icc tLo tHi ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hLoNonneg hHiLeOne
  have hFtHi : GKEK.ham U (sigma tHi) = high := by
    simpa [Fext, F, hclEq ⟨htHi.1, hHiLeOne⟩] using hFHi
  have hFtLo : GKEK.ham U (sigma tLo) = low := by
    simpa [Fext, F, hclEq ⟨hLoNonneg, le_trans htLo.2 hHiLeOne⟩] using hFLo
  have hBand (s : ℝ) (hs : s ∈ Icc tLo tHi) : low ≤ Fext s ∧ Fext s ≤ high := by
    constructor
    · by_contra hnot
      have hslt : Fext s < low := lt_of_not_ge hnot
      have hsneLo : s ≠ tLo := by
        intro heq
        subst s
        rw [hFLo] at hslt
        exact (lt_irrefl low) hslt
      have hcross : ∃ u ∈ Icc s tHi, Fext u = low := by
        have hval : low ∈ Icc (Fext s) (Fext tHi) := by
          constructor
          · linarith
          · rw [hFHi]
            dsimp [low, high]
            linarith [hrstar]
        obtain ⟨u, hu, hFu⟩ :=
          (intermediate_value_Icc hs.2 hFextCont.continuousOn) hval
        exact ⟨u, hu, hFu⟩
      rcases hcross with ⟨u, hu, hFu⟩
      have hgtLo : tLo < u := by
        have : tLo < s := lt_of_le_of_ne hs.1 (Ne.symm hsneLo)
        exact lt_of_lt_of_le this hu.1
      have huMem : u ∈ SLow :=
        ⟨⟨le_trans hLoNonneg (le_trans hs.1 hu.1), hu.2⟩, hFu⟩
      have huLe : u ≤ tLo := htLoMax huMem
      exact (not_lt_of_ge huLe) hgtLo
    · by_contra hnot
      have hhighlt : high < Fext s := lt_of_not_ge hnot
      have hsneHi : s ≠ tHi := by
        intro heq
        subst s
        rw [hFHi] at hhighlt
        exact (lt_irrefl high) hhighlt
      have hcross : ∃ u ∈ Icc (0 : ℝ) s, Fext u = high := by
        have hstartHigh : Fext 0 ≤ high := by
          have hlowltHigh : low < high := by
            dsimp [low, high]
            linarith [hrstar]
          exact le_of_lt (hstartLow.trans hlowltHigh)
        have hval : high ∈ Icc (Fext 0) (Fext s) := ⟨hstartHigh, hhighlt.le⟩
        obtain ⟨u, hu, hFu⟩ :=
          (intermediate_value_Icc (le_trans hLoNonneg hs.1) hFextCont.continuousOn) hval
        exact ⟨u, hu, hFu⟩
      rcases hcross with ⟨u, hu, hFu⟩
      have hltHi : u < tHi := by
        have : s < tHi := lt_of_le_of_ne hs.2 hsneHi
        exact lt_of_le_of_lt hu.2 this
      have huMem : u ∈ SHigh :=
        ⟨⟨hu.1, le_trans hu.2 (le_trans hs.2 htHi.2)⟩, hFu⟩
      have hHiLe : tHi ≤ u := htHiMin huMem
      exact (not_lt_of_ge hHiLe) hltHi
  have hKlo : sigma tLo ∈ K := by
    change GKEK.ham U (sigma tLo) ≤ high
    rw [hFtLo]
    dsimp [low, high]
    linarith [hrstar]
  have hKhi : sigma tHi ∈ K := by
    change GKEK.ham U (sigma tHi) ≤ high
    rw [hFtHi]
  have hEnergyDiff : rstar / 8 ≤ |GKEK.ham U (sigma tHi) - GKEK.ham U (sigma tLo)| := by
    rw [hFtHi, hFtLo]
    rw [abs_of_nonneg (show 0 ≤ high - low by
      dsimp [high, low]
      linarith [hrstar])]
    dsimp [high, low]
    nlinarith
  have hEnergyPath : rstar / 8 ≤ (Kham : ℝ) * ‖sigma tHi - sigma tLo‖ := by
    have hLip := hKham.dist_le_mul (sigma tHi) hKhi (sigma tLo) hKlo
    rw [Real.dist_eq, dist_eq_norm] at hLip
    exact hEnergyDiff.trans hLip
  have hsubAC : AbsolutelyContinuousOnInterval sigma tLo tHi := by
    apply hσ.mono
    rw [uIcc_of_le hLoLtHi.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hLoNonneg hHiLeOne
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => sigma tLo) tLo tHi :=
    (LipschitzWith.const (sigma tLo)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hPathLength :=
    hsubAC.norm_sub_le_integral_norm_deriv_sub hconst rfl (right_mem_Icc.mpr hLoLtHi.le)
  have hPathLength' :
      ‖sigma tHi - sigma tLo‖ ≤ ∫ t in tLo..tHi, ‖deriv sigma t‖ := by
    simpa [deriv_const, sub_zero] using hPathLength
  have hPbound (v : GKEK.Phase d) :
      ‖v‖ ≤ ‖P.toContinuousLinearMap‖ * ‖P.symm v‖ := by
    calc
      ‖v‖ = ‖P.toContinuousLinearMap (P.symm v)‖ := by
        exact (congrArg norm (P.apply_symm_apply v)).symm
      _ ≤ ‖P.toContinuousLinearMap‖ * ‖P.symm v‖ := P.toContinuousLinearMap.le_opNorm _
  have hphaseDeriv : IntervalIntegrable (fun t => ‖deriv sigma t‖) volume tLo tHi :=
    hsubAC.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hchartDeriv : IntervalIntegrable
      (fun t => ‖P.symm (deriv sigma t)‖) volume tLo tHi := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hLoLtHi.le).mpr
    have hderivIcc : IntegrableOn (deriv sigma) (Icc tLo tHi) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hLoLtHi.le).mp
        hsubAC.intervalIntegrable_deriv_of_finiteDimensional
    have hmap : IntegrableOn (fun t => P.symm (deriv sigma t)) (Icc tLo tHi) volume :=
      P.symm.toContinuousLinearMap.integrable_comp hderivIcc
    exact hmap.norm
  have hscaledDeriv : IntervalIntegrable
      (fun t => ‖P.toContinuousLinearMap‖ * ‖P.symm (deriv sigma t)‖) volume tLo tHi := by
    have hPnormCont : ContinuousOn (fun _ : ℝ => ‖P.toContinuousLinearMap‖)
        (uIcc tLo tHi) := continuousOn_const
    have hmul := hchartDeriv.mul_continuousOn hPnormCont
    simpa [mul_comm] using hmul
  have hlengthCompare :
      (∫ t in tLo..tHi, ‖deriv sigma t‖) ≤
        ‖P.toContinuousLinearMap‖ * ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := by
    calc
      (∫ t in tLo..tHi, ‖deriv sigma t‖) ≤
          ∫ t in tLo..tHi, ‖P.toContinuousLinearMap‖ * ‖P.symm (deriv sigma t)‖ :=
        intervalIntegral.integral_mono_on hLoLtHi.le hphaseDeriv hscaledDeriv (by
          intro t ht
          exact hPbound (deriv sigma t))
      _ = ‖P.toContinuousLinearMap‖ * ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ :=
        intervalIntegral.integral_const_mul _ _
  have hEnergyByLength :
      rstar / 8 ≤ (Kham : ℝ) * ‖P.toContinuousLinearMap‖ *
        ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := by
    calc
      rstar / 8 ≤ (Kham : ℝ) * ‖sigma tHi - sigma tLo‖ := hEnergyPath
      _ ≤ (Kham : ℝ) * ∫ t in tLo..tHi, ‖deriv sigma t‖ :=
        mul_le_mul_of_nonneg_left hPathLength' (by positivity)
      _ ≤ (Kham : ℝ) * (‖P.toContinuousLinearMap‖ *
          ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖) :=
        mul_le_mul_of_nonneg_left hlengthCompare (by positivity)
      _ = _ := by ring
  have hLengthLower : c ≤ ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := by
    have hnonneg : 0 ≤ ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ :=
      intervalIntegral.integral_nonneg hLoLtHi.le (fun t ht => norm_nonneg _)
    have hKnonneg : 0 ≤ (Kham : ℝ) := Kham.coe_nonneg
    have hPnonneg : 0 ≤ ‖P.toContinuousLinearMap‖ := norm_nonneg _
    have hcoeff : (Kham : ℝ) * ‖P.toContinuousLinearMap‖ ≤
        ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1) := by
      nlinarith [mul_nonneg hKnonneg hPnonneg]
    have hproduct : rstar ≤
        8 * ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1) *
          ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := by
      have hproduct' := mul_le_mul_of_nonneg_right hcoeff hnonneg
      calc
        rstar ≤ 8 * ((Kham : ℝ) * ‖P.toContinuousLinearMap‖ *
            ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖) := by
          nlinarith [hEnergyByLength]
        _ ≤ 8 * (((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1) *
            ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖) :=
          mul_le_mul_of_nonneg_left hproduct' (by norm_num)
        _ = 8 * ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1) *
            ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := by ring
    rw [show c = rstar / (8 * ((Kham : ℝ) + 1) *
        (‖P.toContinuousLinearMap‖ + 1)) by rfl]
    rw [div_le_iff₀ (by positivity :
      0 < 8 * ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1))]
    calc
      rstar ≤ 8 * ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1) *
          ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := hproduct
      _ = (∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖) *
          (8 * ((Kham : ℝ) + 1) * (‖P.toContinuousLinearMap‖ + 1)) := by ring
  have hderivFull : IntervalIntegrable (fun t => ‖P.symm (deriv sigma t)‖) volume 0 1 := by
    have hderivIcc : IntegrableOn (deriv sigma) (Icc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
        hσ.intervalIntegrable_deriv_of_finiteDimensional
    have hmap : IntegrableOn (fun t => P.symm (deriv sigma t)) (Icc (0 : ℝ) 1) volume :=
      P.symm.toContinuousLinearMap.integrable_comp hderivIcc
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)).mpr hmap.norm
  have hExp : ContinuousOn (fun t => Real.exp (F t / ε)) (Icc (0 : ℝ) 1) := by
    exact Real.continuous_exp.comp_continuousOn (hFcont.div_const ε)
  have hweightedBase : IntegrableOn
      (fun t => ‖P.symm (deriv sigma t)‖ * Real.exp (F t / ε))
      (Icc (0 : ℝ) 1) volume := by
    have hspeedIcc : IntegrableOn (fun t => ‖P.symm (deriv sigma t)‖)
        (Icc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
        hderivFull
    exact hspeedIcc.mul_continuousOn hExp isCompact_Icc
  have hweighted : IntegrableOn
      (fun t => Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖)
      (Icc (0 : ℝ) 1) volume := by
    simpa [mul_comm] using hweightedBase
  have hweightSeg : IntegrableOn
      (fun t => Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖)
      (Icc tLo tHi) volume := hweighted.mono_set hCrossIcc
  have hspeedSeg : IntegrableOn (fun t => ‖P.symm (deriv sigma t)‖)
      (Icc tLo tHi) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hLoLtHi.le).mp hchartDeriv
  have hlowWeightedInt : IntegrableOn
      (fun t => Real.exp (low / ε) * ‖P.symm (deriv sigma t)‖)
      (Icc tLo tHi) volume := by
    have hexpLowCont : ContinuousOn (fun _ : ℝ => Real.exp (low / ε))
        (Icc tLo tHi) := continuousOn_const
    have hmul := hspeedSeg.mul_continuousOn hexpLowCont isCompact_Icc
    simpa [mul_comm] using hmul
  have hpointwiseLow : ∀ t ∈ Icc tLo tHi,
      Real.exp (low / ε) * ‖P.symm (deriv sigma t)‖ ≤
      Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := hCrossIcc ht
    have hband := hBand t (by simpa [Fext, hclEq ht01] using ht)
    have hexp : Real.exp (low / ε) ≤ Real.exp (F t / ε) := by
      apply Real.exp_le_exp.mpr
      have hbandF : low ≤ F t := by
        simpa [Fext, hclEq ht01] using hband.1
      exact div_le_div_of_nonneg_right hbandF hε.le
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  have hweightInterval :
      (∫ t in tLo..tHi, Real.exp (low / ε) * ‖P.symm (deriv sigma t)‖) ≤
        ∫ t in tLo..tHi, Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := by
    have hlowInt : IntervalIntegrable
        (fun t => Real.exp (low / ε) * ‖P.symm (deriv sigma t)‖) volume tLo tHi := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hLoLtHi.le).mpr
      exact hlowWeightedInt
    have hhighInt : IntervalIntegrable
        (fun t => Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖) volume tLo tHi := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hLoLtHi.le).mpr
      exact hweightSeg
    exact intervalIntegral.integral_mono_on hLoLtHi.le hlowInt hhighInt hpointwiseLow
  have hsegmentWeighted :
      Real.exp (low / ε) * ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ ≤
        ∫ t in Icc tLo tHi,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := by
    calc
      Real.exp (low / ε) * ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ =
          ∫ t in tLo..tHi,
            Real.exp (low / ε) * ‖P.symm (deriv sigma t)‖ :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in tLo..tHi, Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ :=
        hweightInterval
      _ = ∫ t in Icc tLo tHi,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLoLtHi.le]
  have hfullWeighted :
      (∫ t in Icc tLo tHi,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖) ≤
        ∫ t in Icc (0 : ℝ) 1,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := by
    apply setIntegral_mono_set hweighted
    · filter_upwards with t
      positivity
    · exact hCrossIcc.eventuallySubset
  have hfinal :
      c * Real.exp (low / ε) ≤
        ∫ t in Icc (0 : ℝ) 1,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := by
    calc
      c * Real.exp (low / ε) ≤
          Real.exp (low / ε) * ∫ t in tLo..tHi, ‖P.symm (deriv sigma t)‖ := by
        simpa [mul_comm] using
          (mul_le_mul_of_nonneg_left hLengthLower (Real.exp_nonneg (low / ε)))
      _ ≤ ∫ t in Icc tLo tHi,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := hsegmentWeighted
      _ ≤ ∫ t in Icc (0 : ℝ) 1,
          Real.exp (F t / ε) * ‖P.symm (deriv sigma t)‖ := hfullWeighted
  -- Reuse the fixed compact band and Lipschitz constant for every path and temperature.
  simpa [F, low] using hfinal

end GKEK.Internal.Diffusive

end
