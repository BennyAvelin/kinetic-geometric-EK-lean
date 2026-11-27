/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkKilledTimeOrder
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedTruncatedPoisson
public import GeometricKineticEK.Helper.Assembly.EqEkTSelection
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingInfiniteTimeContinuity
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingInfiniteTimeLocalEnergy
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingSurvivalDecay
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitIdentifyInnerLimit
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-! # Exterior Poisson equation for the selected mean hitting time

Equation (eq:ek-poisson-global). At fixed noise `ε > 0` the selected mean hitting time
`T_ε = Raw.hitTime (w ε)` equals the infinite-time occupation of the selected killed evolution
outside `B`, is finite, nonnegative and continuous there, has local `L²` momentum regularity, and
solves `-L_ε T_ε = 1` in exterior distributions. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Assembly

/-! ### The closed terminal and the inner infimum -/

private theorem pgTerminalIsClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : IsClosed B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq')
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hq').pow 2 |>.add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hsum continuous_const

/-- For `x ∉ B` and every horizon `t ≥ 0`, the inner infimum over rates of the extended time
integrals is the extended integral of the canonical infimum `w_ε`. -/
private theorem pgInnerEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    {x : GKEK.Phase d} (hx : x ∉ B) (t : ℝ≥0) :
    (⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w ε k.1 s x)) =
      ENNReal.ofReal
        (∫ s in (0 : ℝ)..(t : ℝ),
          GKEK.Internal.Assembly.selectedKilledEvolution w ε s x) := by
  rcases eq_zero_or_pos t with h0 | hpos
  · have ht : (t : ℝ) = 0 := by exact_mod_cast h0
    rw [ht]
    simp only [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact le_antisymm
      (iInf_le (fun _ : {k : ℝ // 0 < k} => (0 : ℝ≥0∞)) ⟨1, one_pos⟩) bot_le
  · have hT : 0 < (t : ℝ) := by exact_mod_cast hpos
    have hid := GKEK.Internal.Assembly.penaltyLimitIdentifyInnerLimit U qa qb hU γ ε hγ hε lam
      hlevel B hB w hw (t : ℝ) hT x hx
    have hfin : (⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w ε k.1 s x)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ ⟨1, one_pos⟩)
    calc (⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w ε k.1 s x))
        = ENNReal.ofReal ((⨅ k : {k : ℝ // 0 < k},
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w ε k.1 s x)).toReal) :=
          (ENNReal.ofReal_toReal hfin).symm
      _ = _ := by rw [← hid]; rfl

/-- On the exterior of `B` the frozen hitting time equals the extended infinite-time
occupation of the canonical killed evolution. -/
private theorem pgHitTimeEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    {x : GKEK.Phase d} (hx : x ∉ B) :
    GKEK.Raw.hitTime (fun k t y => w ε k t y) x =
      GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x :=
  (ekSelectedTime (fun k t y => w ε k t y) x).trans
    (iSup_congr fun t => pgInnerEq U qa qb hU γ ε hγ hε lam hlevel B hB w hw hx t)

/-! ### Transfer of the weak gradient between functions equal on the domain -/

private theorem pgHasWeakGradientCongr {d : ℕ} {D : Set (GKEK.Phase d)}
    {u v : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.HasWeakMomentumGradientOn D u G) (huv : ∀ x ∈ D, u x = v x) :
    GKEK.HasWeakMomentumGradientOn D v G := by
  obtain ⟨hD, hG, hu, hGl, hweak⟩ := h
  refine ⟨hD, hG, ?_, hGl, ?_⟩
  · intro K hK hKD
    refine (hu K hK hKD).ae_eq ?_
    exact (ae_restrict_iff' hK.measurableSet).2
      (Eventually.of_forall fun x hx => huv x (hKD hx))
  · intro φ hφ hφD i
    rw [← hweak φ hφ hφD i]
    refine setIntegral_congr_fun hD.measurableSet fun x hx => ?_
    simp only [huv x hx]

/-! ### Passage to the limit in the truncated weak equations -/

/-- Reduction of an integral over `D` to the compact support of the test. -/
private theorem pgReduce {d : ℕ} {D K : Set (GKEK.Phase d)} (hD : IsOpen D) (hKD : K ⊆ D)
    (f : GKEK.Phase d → ℝ) (hf : ∀ x ∉ K, f x = 0) :
    ∫ x in D, f x ∂volume = ∫ x in K, f x ∂volume :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD fun x hx => hf x hx.2

/-- Limit of the left side of the weak equation: locally uniform convergence of the
potentials on the compact support of the test. -/
private theorem pgLeftLimit {d : ℕ} {D K : Set (GKEK.Phase d)} (hK : IsCompact K) (hKD : K ⊆ D)
    (u : ℕ → GKEK.Phase d → ℝ) (v O : GKEK.Phase d → ℝ)
    (hu : ∀ n, LocallyIntegrableOn (u n) D volume) (hvc : ContinuousOn v D)
    (hOmeas : Measurable O) (COp : ℝ) (hOb : ∀ᵐ x ∂(volume.restrict K), ‖O x‖ ≤ COp)
    (hconv : ∀ δ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, |u n x - v x| < δ) :
    Tendsto (fun n => ∫ x in K, u n x * O x ∂volume) atTop
      (𝓝 (∫ x in K, v x * O x ∂volume)) := by
  obtain ⟨Mv, hMv⟩ := hK.exists_bound_of_continuousOn (hvc.mono hKD)
  obtain ⟨N, hN⟩ := hconv 1 one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (Mv + 1) * COp) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    exact (((hu n).integrableOn_compact_subset hKD hK).aestronglyMeasurable).mul
      hOmeas.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [hOb, ae_restrict_mem hK.measurableSet] with x hxO hxK
    have h1 : ‖u n x‖ ≤ Mv + 1 := by
      have h2 := hN n hn x hxK
      calc ‖u n x‖ = ‖v x + (u n x - v x)‖ := by congr 1; ring
        _ ≤ ‖v x‖ + ‖u n x - v x‖ := norm_add_le _ _
        _ ≤ Mv + 1 := add_le_add (hMv x hxK) (by rw [Real.norm_eq_abs]; exact h2.le)
    rw [norm_mul]
    exact mul_le_mul h1 hxO (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact integrableOn_const hK.measure_lt_top.ne
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    refine Tendsto.mul_const _ ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M, hM⟩ := hconv δ hδ
    exact ⟨M, fun n hn => by simpa [Real.dist_eq] using hM n hn x hx⟩

/-- Limit of the right side of the weak equation: pointwise convergence of the bounded sources. -/
private theorem pgRightLimit {d : ℕ} {D K : Set (GKEK.Phase d)} (hK : IsCompact K) (hKD : K ⊆ D)
    (s : ℕ → GKEK.Phase d → ℝ) (φ : GKEK.Phase d → ℝ)
    (hs : ∀ n, LocallyIntegrableOn (s n) D volume) (hφc : Continuous φ)
    (hlim : ∀ x ∈ D, Tendsto (fun n => s n x) atTop (𝓝 1))
    (hsb : ∀ n, ∀ x ∈ D, |s n x| ≤ 1) :
    Tendsto (fun n => ∫ x in K, s n x * φ x ∂volume) atTop
      (𝓝 (∫ x in K, (1 : ℝ) * φ x ∂volume)) := by
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mφ) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    exact (((hs n).integrableOn_compact_subset hKD hK).aestronglyMeasurable).mul
      hφc.aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]
    have h1 : ‖s n x‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hsb n x (hKD hx)
    calc ‖s n x‖ * ‖φ x‖ ≤ 1 * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ Mφ := by simpa using hMφ x hx
  · exact integrableOn_const hK.measure_lt_top.ne
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    exact (hlim x (hKD hx)).mul_const _

/-- Abstract passage to the limit in weak equations `-L u_n = s_n` on an open domain `D`, when
`u_n → v` locally uniformly on `D` and `s_n → 1` pointwise, boundedly. -/
private theorem pgWeakLimit {d : ℕ} (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (u s : ℕ → GKEK.Phase d → ℝ) (v : GKEK.Phase d → ℝ)
    (heq : ∀ n, GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε (u n) (s n))
    (hvc : ContinuousOn v D)
    (hconv : ∀ K, IsCompact K → K ⊆ D → ∀ δ, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, |u n x - v x| < δ)
    (hs : ∀ x ∈ D, Tendsto (fun n => s n x) atTop (𝓝 1))
    (hsb : ∀ n, ∀ x ∈ D, |s n x| ≤ 1) :
    ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      ∫ x in D, v x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in D, (1 : ℝ) * φ x ∂volume := by
  intro φ hφ hφD
  have hD : IsOpen D := (heq 0).1
  have hK : IsCompact (tsupport φ) := hφ.2
  have hLipQ : LocallyLipschitzOn (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  obtain ⟨-, hOmeas, -, hOsupp, hOb⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
      Set.univ isOpen_univ hLipQ .forward φ hφ (subset_univ _)
  obtain ⟨COp, -, hOaebound⟩ := hOb
  have hOb' : ∀ᵐ x ∂(volume.restrict (tsupport φ)),
      ‖-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x‖ ≤ COp := by
    filter_upwards [hOaebound] with x hx
    exact hx.2
  have hOzero : ∀ x ∉ tsupport φ, -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
    intro x hx
    have hxO : x ∉ tsupport (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) :=
      fun hm => hx (hOsupp hm)
    exact image_eq_zero_of_notMem_tsupport
      (f := fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) hxO
  have hφzero : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hL := pgLeftLimit hK hφD u v _ (fun n => (heq n).2.1) hvc hOmeas COp hOb'
    (fun δ hδ => hconv _ hK hφD δ hδ)
  have hR := pgRightLimit hK hφD s φ (fun n => (heq n).2.2.1) hφ.1.continuous hs hsb
  have hseq : ∀ n,
      ∫ x in tsupport φ, u n x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) =
        ∫ x in tsupport φ, s n x * φ x := by
    intro n
    rw [← pgReduce hD hφD _ (fun x hx => by rw [hOzero x hx, mul_zero]),
      ← pgReduce hD hφD _ (fun x hx => by rw [hφzero x hx, mul_zero])]
    exact (heq n).2.2.2 φ hφ hφD
  have hlim := tendsto_nhds_unique hL (hR.congr fun n => (hseq n).symm)
  rw [pgReduce hD hφD _ (fun x hx => by rw [hOzero x hx, mul_zero]),
    pgReduce hD hφD _ (fun x hx => by rw [hφzero x hx, mul_zero])]
  exact hlim

/-- Equation (eq:ek-poisson-global). At fixed noise `ε > 0`, outside `B` the selected mean hitting
time `rawT = Raw.hitTime (w ε)` is finite and equals the extended infinite-time occupation of the
selected killed evolution; its real part `T` is nonnegative, continuous, has local `L²` momentum
regularity on `Bᶜ`, and solves `-L_ε T = 1` in distributions on `Bᶜ`. -/
theorem poissonGlobal {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let rawT : GKEK.Phase d → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (fun k t y => w ε k t y) x
    let occ := GKEK.Internal.Assembly.infiniteTimeOccupation
      (GKEK.Internal.Assembly.selectedKilledEvolution w ε)
    (∀ x ∉ B, rawT x < ⊤ ∧ occ x = rawT x) ∧
      let T : GKEK.Phase d → ℝ := fun x => (rawT x).toReal
      (∀ x ∉ B, 0 ≤ T x) ∧ ContinuousOn T Bᶜ ∧ GKEK.MomentumSobolevOn Bᶜ T ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε T (fun _ => 1) := by
  classical
  intro rawT occ
  have hBopen : IsOpen Bᶜ := (pgTerminalIsClosed U lam qb B hB).isOpen_compl
  obtain ⟨-, hfin, hcont, hconv⟩ :=
    GKEK.Internal.Assembly.infiniteTimeContinuity U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  dsimp only at hfin hcont hconv
  have hid : ∀ x ∉ B, rawT x = occ x := fun x hx =>
    pgHitTimeEq U qa qb hU γ ε hγ hε lam hlevel B hB w hw hx
  refine ⟨fun x hx => ⟨?_, (hid x hx).symm⟩, ?_⟩
  · rw [hid x hx]
    exact hfin x hx
  intro T
  have hTeq : ∀ x ∈ Bᶜ, T x = (occ x).toReal := fun x hx => by
    change (rawT x).toReal = _
    rw [hid x hx]
  have hTc : ContinuousOn T Bᶜ := hcont.congr hTeq
  refine ⟨fun x _ => ENNReal.toReal_nonneg, hTc, ?_, ?_⟩
  · obtain ⟨-, Ginf, hG, -⟩ :=
      GKEK.Internal.Assembly.infiniteTimeLocalEnergy U qa qb hU γ ε hγ hε lam hlevel B hB w hw
    exact ⟨Ginf, pgHasWeakGradientCongr hG fun x hx => (hTeq x hx).symm⟩
  · obtain ⟨wRep, -, hRepEq, -, hRepRange, -⟩ :=
      killedTimeOrder U qa qb hU γ ε hγ hε lam hlevel B hB w hw
    have hrange : ∀ t > 0, ∀ x ∉ B,
        0 ≤ GKEK.Internal.Assembly.selectedKilledEvolution w ε t x ∧
          GKEK.Internal.Assembly.selectedKilledEvolution w ε t x ≤ 1 := by
      intro t ht x hx
      rw [← hRepEq t ht x hx]
      exact hRepRange t ht x hx
    have hdecay := survivalDecay U qa qb hU γ ε hγ hε lam hlevel B hB w hw
    have htrunc : ∀ n : ℕ, GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε
        (GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) ((n : ℝ) + 1))
        (fun x => 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε ((n : ℝ) + 1) x) := by
      intro n
      obtain ⟨G, -, -, -, -, h⟩ := selectedTruncatedPoisson U qa qb hU γ ε hγ hε lam hlevel
        B hB w hw ((n : ℝ) + 1) (by positivity)
      exact h
    refine ⟨hBopen, hTc.locallyIntegrableOn hBopen.measurableSet,
      (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _, ?_⟩
    intro φ hφ hφD
    have key := pgWeakLimit U hU.lip γ ε hγ hε Bᶜ _ _ T htrunc hTc ?_ ?_ ?_ φ hφ hφD
    · simpa using key
    · intro K hK hKB δ hδ
      obtain ⟨T₀, hT₀⟩ := hconv K hK hKB δ hδ
      refine ⟨⌈T₀⌉₊, fun n hn x hx => ?_⟩
      have h1 : T₀ ≤ (n : ℝ) + 1 := by
        have : T₀ ≤ (n : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast hn)
        linarith
      rw [hTeq x (hKB hx)]
      exact hT₀ _ h1 x hx
    · intro x hx
      have h0 := (hdecay x hx).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ =>
          1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε ((n : ℝ) + 1) x) atTop
          (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
      simpa using h2
    · intro n x hx
      obtain ⟨h0, h1⟩ := hrange ((n : ℝ) + 1) (by positivity) x hx
      rw [abs_le]
      constructor <;> linarith

end GKEK.Internal.Assembly

end
