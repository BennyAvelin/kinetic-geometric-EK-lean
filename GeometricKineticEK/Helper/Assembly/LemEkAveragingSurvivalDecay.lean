/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkKilledTimeOrder
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingInfiniteTimeContinuity

/-! # Decay of the selected killed survival function

The survival decay step in the proof of Proposition (lem:ek-averaging) (Step 4 of the proof of
Proposition (lem:ek-averaging)): at fixed noise `ε > 0`, the survival function `w_ε(t, x)` of the
selected killed evolution decreases to `0` as `t → ∞` at every point `x` outside the terminal `B`.

The proof combines the time order equation (eq:ek-killed-time-order), which makes `t ↦ w_ε(t, x)` a
nonnegative nonincreasing function on `(0, ∞)`, with the finiteness of the infinite-time occupation
`∫₀^∞ w_ε(t, x) dt = u_∞(x) < ∞` from the infinite time continuity step in the proof of Proposition
(lem:ek-averaging). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

/-- A nonnegative nonincreasing function on `(0, ∞)` whose integrals over `(0, T]` are bounded
independently of `T` tends to `0` at infinity. -/
private theorem survivalDecay_tendsto_of_antitone_integral (f : ℝ → ℝ) (M : ℝ)
    (hnonneg : ∀ t, 0 < t → 0 ≤ f t)
    (hanti : ∀ s t : ℝ, 0 < s → 0 < t → f (t + s) ≤ f t)
    (hint : ∀ T : ℝ, 0 < T → IntegrableOn f (Ioc 0 T))
    (hM : ∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, f t ≤ M) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact lt_of_lt_of_le ha (hnonneg t ht)
  · by_contra hcon
    have hfreq : ∃ᶠ t in atTop, b ≤ f t := by
      simpa [Filter.Frequently, not_lt] using hcon
    have hlow : ∀ s : ℝ, 0 < s → b ≤ f s := by
      intro s hs
      obtain ⟨t, hbt, hst⟩ := (hfreq.and_eventually (eventually_gt_atTop s)).exists
      have h1 : f (s + (t - s)) ≤ f s := hanti (t - s) s (sub_pos.mpr hst) hs
      have h2 : s + (t - s) = t := by ring
      rw [h2] at h1
      exact hbt.trans h1
    set T : ℝ := |M| / b + 1 with hT
    have hTpos : 0 < T := by
      have : 0 ≤ |M| / b := by positivity
      linarith
    have hbound := hM T hTpos
    have hge : ∫ t in (0 : ℝ)..T, b ≤ ∫ t in (0 : ℝ)..T, f t := by
      rw [intervalIntegral.integral_of_le hTpos.le, intervalIntegral.integral_of_le hTpos.le]
      refine setIntegral_mono_on ?_ (hint T hTpos) measurableSet_Ioc ?_
      · exact integrableOn_const (by simp)
      · intro t ht
        exact hlow t ht.1
    have hconst : ∫ t in (0 : ℝ)..T, b = T * b := by simp
    have hTb : T * b = |M| + b := by
      rw [hT]
      field_simp
    have hMabs : M ≤ |M| := le_abs_self M
    linarith

/-- Interval integrability on `(0, T]` of a function that is continuous on `(0, ∞)` and bounded
there. -/
private theorem survivalDecay_integrableOn_Ioc (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Ioi 0)) (hbd : ∀ t, 0 < t → |f t| ≤ 1)
    (T : ℝ) (_hT : 0 < T) : IntegrableOn f (Ioc 0 T) := by
  have hsub : Ioc 0 T ⊆ Ioi 0 := fun t ht => ht.1
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) :=
    (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
  refine Integrable.of_bound hmeas 1 ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  simpa [Real.norm_eq_abs] using hbd t ht.1

/-- The survival decay step in the proof of Proposition (lem:ek-averaging). For fixed noise `ε > 0`,
the survival function of the selected killed evolution, `w_ε(t, x) = ⨅ k > 0, w ε k t x`, tends to
`0` as `t → ∞` at every `x ∉ B`. -/
theorem survivalDecay {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ x ∉ B, Filter.Tendsto (fun t : ℝ => ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x)
      Filter.atTop (nhds 0) := by
  intro x hx
  obtain ⟨wRep, hRepCont, hRepEq, -, hRepRange, hRepOrder⟩ :=
    killedTimeOrder U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  obtain ⟨-, hfin, -, -⟩ :=
    infiniteTimeContinuity U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  have hfinx := hfin x hx
  set wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε with hwε
  -- the slice of the representative at `x` is continuous on `(0, ∞)`
  have hslice : ContinuousOn (fun t : ℝ => wRep t x) (Ioi 0) := by
    have hc : ContinuousOn (fun t : ℝ => (t, x)) (Ioi 0) :=
      (continuous_id.prodMk continuous_const).continuousOn
    refine (hRepCont.comp hc ?_)
    intro t ht
    exact ⟨ht, hx⟩
  have hbd : ∀ t, 0 < t → |wRep t x| ≤ 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := hRepRange t ht x hx
    rw [abs_of_nonneg h0]
    exact h1
  have hint := survivalDecay_integrableOn_Ioc (fun t => wRep t x) hslice hbd
  -- the extended occupation of `wε` bounds the real integrals
  have hMbound : ∀ T : ℝ, 0 < T →
      ∫ t in (0 : ℝ)..T, wRep t x ≤
        (GKEK.Internal.Assembly.infiniteTimeOccupation wε x).toReal := by
    intro T hT
    have heq : ∫ t in (0 : ℝ)..T, wRep t x = ∫ t in (0 : ℝ)..T, wε t x := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro t ht
      exact hRepEq t ht.1 x hx
    rw [heq]
    have hle : ENNReal.ofReal (∫ t in (0 : ℝ)..((⟨T, hT.le⟩ : ℝ≥0) : ℝ), wε t x) ≤
        GKEK.Internal.Assembly.infiniteTimeOccupation wε x :=
      le_iSup (fun T : ℝ≥0 => ENNReal.ofReal (∫ t in (0 : ℝ)..(T : ℝ), wε t x))
        ⟨T, hT.le⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hfinx.ne).mp hle
  have hdecay : Tendsto (fun t : ℝ => wRep t x) atTop (𝓝 0) :=
    survivalDecay_tendsto_of_antitone_integral (fun t => wRep t x) _
      (fun t ht => (hRepRange t ht x hx).1)
      (fun s t hs ht => hRepOrder s t hs ht x hx) hint hMbound
  refine hdecay.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact hRepEq t ht x hx

end GKEK.Internal.Assembly

end
