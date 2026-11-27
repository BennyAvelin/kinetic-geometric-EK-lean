/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection
public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecay
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacitySplitLiftingSource

/-! # Full penalty Cauchy limit for kinetic weak capacity -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticWeakCapacityRealAbsSubLe (a b c : ℝ) :
    |a - b| ≤ |a - c| + |c - b| := by
  calc
    |a - b| = ‖(a - c) + (c - b)‖ := by rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ ‖a - c‖ + ‖c - b‖ := norm_add_le _ _
    _ = |a - c| + |c - b| := by simp [Real.norm_eq_abs]

private theorem kineticWeakCapacityApproxSubLe (f a b c e : ℝ) :
    |(f + a - b) - (f + c - e)| ≤ |a - c| + |b - e| := by
  calc
    |(f + a - b) - (f + c - e)| = ‖(a - c) + (e - b)‖ := by
      rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ ‖a - c‖ + ‖e - b‖ := norm_add_le _ _
    _ = |a - c| + |e - b| := by simp [Real.norm_eq_abs]
    _ = |a - c| + |b - e| := by rw [show e - b = -(b - e) by ring, abs_neg]

private theorem kineticWeakCapacityOnePointwiseLimit {d : ℕ}
    (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hbound : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1)
    (f : GKEK.Phase d → ℝ)
    (wPlus wMinus : ℝ → ℝ → GKEK.Phase d → ℝ)
    (WPlus WMinus : ℝ → GKEK.Phase d → ℝ)
    (varpi : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hfixed : ∀ T, 0 < T → ∀ x,
      Tendsto (fun k : {r : ℝ // 0 < r} => wPlus k.1 T x) atTop (𝓝 (WPlus T x)) ∧
      Tendsto (fun k : {r : ℝ // 0 < r} => wMinus k.1 T x) atTop (𝓝 (WMinus T x)))
    (hLift : ∀ j k, 0 < j → j ≤ k.1 → ∀ T, 0 < T → ∀ x,
      |(hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x| ≤ varpi k.1 T x ∧
      varpi k.1 T x ≤ varpi j T x)
    (hdecayCompact : ∀ j, 0 < j → ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ →
      ∃ T0, ∀ T, T0 ≤ T → ∀ x ∈ K, |varpi j T x| < δ) :
    ∃ h : GKEK.Phase d → ℝ,
      (∀ x, Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x) atTop (𝓝 (h x))) ∧
      ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
  classical
  have hcauchy : ∀ x, Cauchy (atTop.map fun k : {r : ℝ // 0 < r} => (hk k).1 x) := by
    intro x
    rw [Metric.cauchy_iff]
    refine ⟨(Filter.map_neBot_iff _).2 atTop_neBot, ?_⟩
    intro ε hε
    let j : {r : ℝ // 0 < r} := ⟨1, by norm_num⟩
    let δ : ℝ := ε / 8
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨T0, hT0⟩ := hdecayCompact j (by norm_num) {x} isCompact_singleton δ hδ
    let T : ℝ := max T0 1
    have hT : 0 < T := by dsimp [T]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hT0' : T0 ≤ T := le_max_left _ _
    have hvarpi : |varpi j T x| < δ := hT0 T hT0' x (Set.mem_singleton _)
    have hwp : ∀ᶠ k : {r : ℝ // 0 < r} in atTop,
        dist (wPlus k.1 T x) (WPlus T x) < δ := by
      simpa [Metric.mem_ball] using
        (hfixed T hT x).1.eventually (Metric.ball_mem_nhds _ hδ)
    have hwm : ∀ᶠ k : {r : ℝ // 0 < r} in atTop,
        dist (wMinus k.1 T x) (WMinus T x) < δ := by
      simpa [Metric.mem_ball] using
        (hfixed T hT x).2.eventually (Metric.ball_mem_nhds _ hδ)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hwp.and hwm)
    let K' := max K j
    refine ⟨(fun k : {r : ℝ // 0 < r} => (hk k).1 x) '' Set.Ici K', ?_, ?_⟩
    · exact Filter.mem_map_iff_exists_image.mpr
        ⟨Set.Ici K', Filter.Ici_mem_atTop K', Set.Subset.rfl⟩
    · intro a ha b hb
      rcases ha with ⟨k, hkK, rfl⟩
      rcases hb with ⟨k', hk'K, rfl⟩
      have hk0 : K ≤ k := le_trans (le_max_left K j) hkK
      have hk'0 : K ≤ k' := le_trans (le_max_left K j) hk'K
      have hjk : j ≤ k := le_trans (le_max_right K j) hkK
      have hjk' : j ≤ k' := le_trans (le_max_right K j) hk'K
      have hKk := hK k hk0
      have hKk' := hK k' hk'0
      have hLiftK := hLift j k (by norm_num) hjk T hT x
      have hLiftK' := hLift j k' (by norm_num) hjk' T hT x
      have hwpDiff : |wPlus k.1 T x - wPlus k'.1 T x| < 2 * δ := by
        have htri := kineticWeakCapacityRealAbsSubLe
          (wPlus k.1 T x) (wPlus k'.1 T x) (WPlus T x)
        have hfirst : |wPlus k.1 T x - WPlus T x| < δ := by
          simpa [Real.dist_eq] using hKk.1
        have hsecond : |WPlus T x - wPlus k'.1 T x| < δ := by
          rw [show WPlus T x - wPlus k'.1 T x =
            -(wPlus k'.1 T x - WPlus T x) by ring, abs_neg]
          simpa [Real.dist_eq] using hKk'.1
        linarith
      have hwmDiff : |wMinus k.1 T x - wMinus k'.1 T x| < 2 * δ := by
        have htri := kineticWeakCapacityRealAbsSubLe
          (wMinus k.1 T x) (wMinus k'.1 T x) (WMinus T x)
        have hfirst : |wMinus k.1 T x - WMinus T x| < δ := by
          simpa [Real.dist_eq] using hKk.2
        have hsecond : |WMinus T x - wMinus k'.1 T x| < δ := by
          rw [show WMinus T x - wMinus k'.1 T x =
            -(wMinus k'.1 T x - WMinus T x) by ring, abs_neg]
          simpa [Real.dist_eq] using hKk'.2
        linarith
      have hkErr : |(hk k).1 x - (f x + wPlus k.1 T x - wMinus k.1 T x)| ≤
          varpi j T x := by
        calc
          _ ≤ varpi k.1 T x := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hLiftK.1
          _ ≤ varpi j T x := hLiftK.2
      have hk'Err : |(hk k').1 x - (f x + wPlus k'.1 T x - wMinus k'.1 T x)| ≤
          varpi j T x := by
        calc
          _ ≤ varpi k'.1 T x := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hLiftK'.1
          _ ≤ varpi j T x := hLiftK'.2
      have hvarpi_le : varpi j T x < δ := lt_of_le_of_lt (le_abs_self _) hvarpi
      have happrox := kineticWeakCapacityApproxSubLe (f x)
        (wPlus k.1 T x) (wMinus k.1 T x)
        (wPlus k'.1 T x) (wMinus k'.1 T x)
      have htotal : |(hk k).1 x - (hk k').1 x| < 6 * δ := by
        have htri₁ := kineticWeakCapacityRealAbsSubLe
          ((hk k).1 x) ((hk k').1 x) (f x + wPlus k.1 T x - wMinus k.1 T x)
        have htri₂ := kineticWeakCapacityRealAbsSubLe
          (f x + wPlus k.1 T x - wMinus k.1 T x) ((hk k').1 x)
          (f x + wPlus k'.1 T x - wMinus k'.1 T x)
        have hboundApprox :
            |(hk k).1 x - (hk k').1 x| ≤
              |(hk k).1 x - (f x + wPlus k.1 T x - wMinus k.1 T x)| +
              |wPlus k.1 T x - wPlus k'.1 T x| +
              |wMinus k.1 T x - wMinus k'.1 T x| +
              |(f x + wPlus k'.1 T x - wMinus k'.1 T x) - (hk k').1 x| := by
          have happrox' :
              |(f x + wPlus k.1 T x - wMinus k.1 T x) -
                (f x + wPlus k'.1 T x - wMinus k'.1 T x)| ≤
                |wPlus k.1 T x - wPlus k'.1 T x| +
                |wMinus k.1 T x - wMinus k'.1 T x| := happrox
          linarith
        have hkerr' :
            |(f x + wPlus k'.1 T x - wMinus k'.1 T x) - (hk k').1 x| ≤ varpi j T x := by
          simpa [abs_sub_comm] using hk'Err
        linarith
      have htotal' : |(hk k).1 x - (hk k').1 x| < ε := by
        have hδsmall : 6 * δ < ε := by dsimp [δ]; nlinarith [hε]
        exact lt_of_lt_of_le htotal hδsmall.le
      simpa [Real.dist_eq] using htotal'
  choose h hh using fun x => (cauchy_iff_exists_le_nhds).mp (hcauchy x)
  refine ⟨h, ?_, ?_⟩
  · exact hh
  · intro x
    exact ⟨ge_of_tendsto' (hh x) (fun k => (hbound k x).1),
      le_of_tendsto' (hh x) (fun k => (hbound k x).2)⟩

private theorem kineticWeakCapacityContinuousSlice {d : ℕ}
    (g : ℝ → GKEK.Phase d → ℝ)
    (hg : ContinuousOn (Function.uncurry g)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    {T : ℝ} (hT : 0 < T) : Continuous (g T) := by
  apply continuousOn_univ.mp
  have hmap : ContinuousOn (fun x : GKEK.Phase d => (T, x)) Set.univ := by
    fun_prop
  have hmaps : MapsTo (fun x : GKEK.Phase d => (T, x)) Set.univ
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x hx
    exact ⟨hT, Set.mem_univ _⟩
  simpa only [Function.comp_def, Function.uncurry] using hg.comp hmap hmaps

private def kineticWeakCapacityPositiveSeq (n : ℕ) : {r : ℝ // 0 < r} :=
  ⟨(n : ℝ) + 1, by positivity⟩

private theorem kineticWeakCapacityPositiveSeq_tendsto :
    Tendsto kineticWeakCapacityPositiveSeq atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  obtain ⟨n, hn⟩ := exists_nat_ge r.1
  filter_upwards [Filter.Ici_mem_atTop n] with m hm
  change r.1 ≤ (m : ℝ) + 1
  have hnm : (n : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Set.mem_Ici.mp hm)
  exact le_trans hn (le_trans hnm (by linarith))

set_option maxHeartbeats 400000 in
-- The Gibbs-integral estimate combines three square-integrable terms; its nested integral
-- linearity elaboration exceeds the default heartbeat limit.
set_option linter.style.haveILetI false in
private theorem kineticWeakCapacityOneL2Limit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hfinite : IsFiniteMeasure (GKEK.gibbs U ε))
    (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hbound : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1)
    (f : GKEK.Phase d → ℝ)
    (wPlus wMinus : ℝ → ℝ → GKEK.Phase d → ℝ) (C : ℝ)
    (hbarrier : ∀ k T, 0 < k → 0 < T → ∀ x,
      0 ≤ wPlus k T x ∧ wPlus k T x ≤ T * C ∧
      0 ≤ wMinus k T x ∧ wMinus k T x ≤ T * C)
    (WPlus WMinus : ℝ → GKEK.Phase d → ℝ)
    (hfixed : ∀ T, 0 < T → ∀ x,
      Tendsto (fun k : {r : ℝ // 0 < r} => wPlus k.1 T x) atTop (𝓝 (WPlus T x)) ∧
      Tendsto (fun k : {r : ℝ // 0 < r} => wMinus k.1 T x) atTop (𝓝 (WMinus T x)))
    (hfixedL2 : ∀ T, 0 < T →
      Tendsto (fun k : {r : ℝ // 0 < r} =>
        ∫ x, (wPlus k.1 T x - WPlus T x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
      Tendsto (fun k : {r : ℝ // 0 < r} =>
        ∫ x, (wMinus k.1 T x - WMinus T x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (hSplitCont : ∀ k, 0 < k →
      ContinuousOn (Function.uncurry (wPlus k))
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      ContinuousOn (Function.uncurry (wMinus k))
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (varpi : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hLift : ∀ j k, 0 < j → j ≤ k.1 → ∀ T, 0 < T → ∀ x,
      |(hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x| ≤ varpi k.1 T x ∧
      varpi k.1 T x ≤ varpi j T x)
    (hdecayL2 : ∀ j, 0 < j → ∀ T, 0 < T →
      MemLp (varpi j T) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      Tendsto (fun S => ∫ x, (varpi j S x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (h : GKEK.Phase d → ℝ)
    (hlim : ∀ x, Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x) atTop (𝓝 (h x)))
    (hhbound : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    Tendsto (fun k : {r : ℝ // 0 < r} =>
      ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
  classical
  letI instCapacityFullPenaltyCauchyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := hfinite
  have hseqLim : ∀ x, Tendsto
      (fun n => (hk (kineticWeakCapacityPositiveSeq n)).1 x) atTop (𝓝 (h x)) := by
    intro x
    exact (hlim x).comp kineticWeakCapacityPositiveSeq_tendsto
  have hmeas : Measurable h :=
    measurable_of_tendsto_metrizable
      (fun n => (hk (kineticWeakCapacityPositiveSeq n)).continuous_toFun.measurable)
      (tendsto_pi_nhds.mpr hseqLim)
  have hMemBound : ∀ g : GKEK.Phase d → ℝ, Measurable g → ∀ B : ℝ,
      (∀ x, |g x| ≤ B) → MemLp g (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro g hg B hB
    refine MemLp.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hB x
  have hhmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    apply hMemBound h hmeas 1
    intro x
    exact abs_le.mpr ⟨by linarith [(hhbound x).1], (hhbound x).2⟩
  have hhkMem : ∀ k, MemLp (fun x => (hk k).1 x) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := by
    intro k
    apply hMemBound _ (hk k).continuous_toFun.measurable 1
    intro x
    exact abs_le.mpr ⟨by linarith [(hbound k x).1], (hbound k x).2⟩
  let j : {r : ℝ // 0 < r} := ⟨1, by norm_num⟩
  have hdecayIntegral := (hdecayL2 j (by norm_num) 1 (by norm_num)).2
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ : ℝ := η / 24
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (hdecayIntegral.eventually (isOpen_Iio.mem_nhds hδ))
  let T : ℝ := max S 1
  have hT : 0 < T := by dsimp [T]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hST : S ≤ T := le_max_left _ _
  have hρsmall : ∫ x, (varpi j.1 T x) ^ 2 ∂GKEK.gibbs U ε < δ := hS T hST
  have hρmem : MemLp (varpi j.1 T) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    (hdecayL2 j (by norm_num) T hT).1
  have hρint : Integrable (fun x => (varpi j.1 T x) ^ 2) (GKEK.gibbs U ε) :=
    hρmem.integrable_sq
  have hTC : 0 ≤ T * C := by
    have h := hbarrier 1 T (by norm_num) hT 0
    exact le_trans h.1 h.2.1
  have hWPlusLower : ∀ x, 0 ≤ WPlus T x := by
    intro x
    exact ge_of_tendsto' (hfixed T hT x).1 (fun k => (hbarrier k.1 T k.2 hT x).1)
  have hWPlusUpper : ∀ x, WPlus T x ≤ T * C := by
    intro x
    exact le_of_tendsto' (hfixed T hT x).1 (fun k => (hbarrier k.1 T k.2 hT x).2.1)
  have hWMinusLower : ∀ x, 0 ≤ WMinus T x := by
    intro x
    exact ge_of_tendsto' (hfixed T hT x).2 (fun k => (hbarrier k.1 T k.2 hT x).2.2.1)
  have hWMinusUpper : ∀ x, WMinus T x ≤ T * C := by
    intro x
    exact le_of_tendsto' (hfixed T hT x).2 (fun k => (hbarrier k.1 T k.2 hT x).2.2.2)
  have hWPlusMeas : Measurable (WPlus T) :=
    measurable_of_tendsto_metrizable
      (fun n => (kineticWeakCapacityContinuousSlice
        (wPlus (kineticWeakCapacityPositiveSeq n).1)
        (hSplitCont (kineticWeakCapacityPositiveSeq n).1
          (kineticWeakCapacityPositiveSeq n).2).1 hT).measurable)
      (tendsto_pi_nhds.mpr (fun x =>
        ((hfixed T hT x).1).comp kineticWeakCapacityPositiveSeq_tendsto))
  have hWMinusMeas : Measurable (WMinus T) :=
    measurable_of_tendsto_metrizable
      (fun n => (kineticWeakCapacityContinuousSlice
        (wMinus (kineticWeakCapacityPositiveSeq n).1)
        (hSplitCont (kineticWeakCapacityPositiveSeq n).1
          (kineticWeakCapacityPositiveSeq n).2).2 hT).measurable)
      (tendsto_pi_nhds.mpr (fun x =>
        ((hfixed T hT x).2).comp kineticWeakCapacityPositiveSeq_tendsto))
  have hPlusDiffMem : ∀ k : {r : ℝ // 0 < r}, MemLp (fun x => wPlus k.1 T x - WPlus T x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro k
    apply hMemBound _
      ((kineticWeakCapacityContinuousSlice (wPlus k.1)
        (hSplitCont k.1 k.2).1 hT).measurable.sub hWPlusMeas)
      (2 * (T * C))
    intro x
    have hw : |wPlus k.1 T x| ≤ T * C := by
      rw [abs_of_nonneg (hbarrier k.1 T k.2 hT x).1]
      exact (hbarrier k.1 T k.2 hT x).2.1
    have hW : |WPlus T x| ≤ T * C := by
      rw [abs_of_nonneg (hWPlusLower x)]
      exact hWPlusUpper x
    calc
      |wPlus k.1 T x - WPlus T x| ≤ |wPlus k.1 T x| + |WPlus T x| := by
        simpa using kineticWeakCapacityRealAbsSubLe _ _ 0
      _ ≤ 2 * (T * C) := by nlinarith
  have hMinusDiffMem : ∀ k : {r : ℝ // 0 < r}, MemLp (fun x => wMinus k.1 T x - WMinus T x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro k
    apply hMemBound _
      ((kineticWeakCapacityContinuousSlice (wMinus k.1)
        (hSplitCont k.1 k.2).2 hT).measurable.sub hWMinusMeas)
      (2 * (T * C))
    intro x
    have hw : |wMinus k.1 T x| ≤ T * C := by
      rw [abs_of_nonneg (hbarrier k.1 T k.2 hT x).2.2.1]
      exact (hbarrier k.1 T k.2 hT x).2.2.2
    have hW : |WMinus T x| ≤ T * C := by
      rw [abs_of_nonneg (hWMinusLower x)]
      exact hWMinusUpper x
    calc
      |wMinus k.1 T x - WMinus T x| ≤ |wMinus k.1 T x| + |WMinus T x| := by
        simpa using kineticWeakCapacityRealAbsSubLe _ _ 0
      _ ≤ 2 * (T * C) := by nlinarith
  have hlimErr : ∀ x, |h x - f x - WPlus T x + WMinus T x| ≤ varpi j.1 T x := by
    intro x
    have hExpr : Tendsto
        (fun k : {r : ℝ // 0 < r} =>
          (hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x)
        atTop (𝓝 (h x - f x - WPlus T x + WMinus T x)) := by
      exact (((hlim x).sub tendsto_const_nhds).sub (hfixed T hT x).1).add
        (hfixed T hT x).2
    have hExprAbs : Tendsto
        (fun k : {r : ℝ // 0 < r} =>
          |(hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x|)
        atTop (𝓝 |h x - f x - WPlus T x + WMinus T x|) := hExpr.abs
    have hEvent : ∀ᶠ k : {r : ℝ // 0 < r} in atTop,
        |(hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x| ≤ varpi j.1 T x := by
      apply Filter.eventually_atTop.2
      refine ⟨j, ?_⟩
      intro k hjk
      exact ((hLift j.1 k j.2 hjk T hT x).1.trans (hLift j.1 k j.2 hjk T hT x).2)
    exact le_of_tendsto hExprAbs hEvent
  have hfixedPlusEvent : ∀ᶠ k : {r : ℝ // 0 < r} in atTop,
      ∫ x, (wPlus k.1 T x - WPlus T x) ^ 2 ∂GKEK.gibbs U ε < δ :=
    (hfixedL2 T hT).1.eventually (isOpen_Iio.mem_nhds hδ)
  have hfixedMinusEvent : ∀ᶠ k : {r : ℝ // 0 < r} in atTop,
      ∫ x, (wMinus k.1 T x - WMinus T x) ^ 2 ∂GKEK.gibbs U ε < δ :=
    (hfixedL2 T hT).2.eventually (isOpen_Iio.mem_nhds hδ)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hfixedPlusEvent.and hfixedMinusEvent)
  let K' := max K j
  filter_upwards [Filter.Ici_mem_atTop K'] with k hkK
  have hjk : j ≤ k := le_trans (le_max_right K j) hkK
  have hplusSqMem : MemLp (fun x => wPlus k.1 T x - WPlus T x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hPlusDiffMem k
  have hminusSqMem : MemLp (fun x => wMinus k.1 T x - WMinus T x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hMinusDiffMem k
  have hleftMem : MemLp (fun x => (hk k).1 x - h x)
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := (hhkMem k).sub hhmem
  have hplusSqInt : Integrable (fun x => (wPlus k.1 T x - WPlus T x) ^ 2)
      (GKEK.gibbs U ε) := hplusSqMem.integrable_sq
  have hminusSqInt : Integrable (fun x => (wMinus k.1 T x - WMinus T x) ^ 2)
      (GKEK.gibbs U ε) := hminusSqMem.integrable_sq
  have hleftInt : Integrable (fun x => ((hk k).1 x - h x) ^ 2)
      (GKEK.gibbs U ε) := hleftMem.integrable_sq
  let pSq : GKEK.Phase d → ℝ := fun x => (wPlus k.1 T x - WPlus T x) ^ 2
  let qSq : GKEK.Phase d → ℝ := fun x => (wMinus k.1 T x - WMinus T x) ^ 2
  let rSq : GKEK.Phase d → ℝ := fun x => (varpi j.1 T x) ^ 2
  have hpSqInt : Integrable pSq (GKEK.gibbs U ε) := by simpa [pSq] using hplusSqInt
  have hqSqInt : Integrable qSq (GKEK.gibbs U ε) := by simpa [qSq] using hminusSqInt
  have hrSqInt : Integrable rSq (GKEK.gibbs U ε) := by simpa [rSq] using hρint
  have hsumInt : Integrable (fun x => 3 * (pSq x + qSq x) + 12 * rSq x)
      (GKEK.gibbs U ε) := (hpSqInt.add hqSqInt).const_mul 3 |>.add (hrSqInt.const_mul 12)
  have hpointwise : ∀ x,
      ((hk k).1 x - h x) ^ 2 ≤
        3 * (pSq x + qSq x) + 12 * rSq x := by
    intro x
    have hρnonneg : 0 ≤ varpi j.1 T x := le_trans (abs_nonneg _) (hlimErr x)
    have happroxErr :
        |(hk k).1 x - h x| ≤
          |wPlus k.1 T x - WPlus T x| +
          |wMinus k.1 T x - WMinus T x| + 2 * varpi j.1 T x := by
      have hErrK : |(hk k).1 x - (f x + wPlus k.1 T x - wMinus k.1 T x)| ≤
          varpi j.1 T x := by
        calc
          |(hk k).1 x - (f x + wPlus k.1 T x - wMinus k.1 T x)| =
              |(hk k).1 x - f x - wPlus k.1 T x + wMinus k.1 T x| := by
            congr 1
            ring
          _ ≤ varpi k.1 T x := (hLift j.1 k j.2 hjk T hT x).1
          _ ≤ varpi j.1 T x := (hLift j.1 k j.2 hjk T hT x).2
      have hErrLimit : |(f x + WPlus T x - WMinus T x) - h x| ≤ varpi j.1 T x := by
        rw [show (f x + WPlus T x - WMinus T x) - h x =
          -(h x - f x - WPlus T x + WMinus T x) by ring, abs_neg]
        exact hlimErr x
      have hApprox := kineticWeakCapacityApproxSubLe (f x)
        (wPlus k.1 T x) (wMinus k.1 T x) (WPlus T x) (WMinus T x)
      have htri₁ := kineticWeakCapacityRealAbsSubLe
        ((hk k).1 x) (h x) (f x + wPlus k.1 T x - wMinus k.1 T x)
      have htri₂ := kineticWeakCapacityRealAbsSubLe
        (f x + wPlus k.1 T x - wMinus k.1 T x) (h x)
        (f x + WPlus T x - WMinus T x)
      have happrox' :
          |(f x + wPlus k.1 T x - wMinus k.1 T x) -
            (f x + WPlus T x - WMinus T x)| ≤
            |wPlus k.1 T x - WPlus T x| + |wMinus k.1 T x - WMinus T x| := hApprox
      linarith
    let p := |wPlus k.1 T x - WPlus T x|
    let q := |wMinus k.1 T x - WMinus T x|
    let r := 2 * varpi j.1 T x
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hsum : |(hk k).1 x - h x| ≤ p + q + r := by
      simpa [p, q, r, add_assoc] using happroxErr
    have hsq : |(hk k).1 x - h x| ^ 2 ≤ (p + q + r) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum)
        (add_nonneg (abs_nonneg ((hk k).1 x - h x)) (add_nonneg hp (add_nonneg hq hr)))]
    have hthree : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
      nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]
    calc
      ((hk k).1 x - h x) ^ 2 = |(hk k).1 x - h x| ^ 2 := by rw [sq_abs]
      _ ≤ (p + q + r) ^ 2 := hsq
      _ ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := hthree
      _ = 3 * (pSq x + qSq x) + 12 * rSq x := by
        simp [p, q, r, pSq, qSq, rSq, sq_abs]; ring
  have hRhsIntegral :
      ∫ x, 3 * (pSq x + qSq x) + 12 * rSq x ∂GKEK.gibbs U ε =
      3 * ((∫ x, pSq x ∂GKEK.gibbs U ε) + (∫ x, qSq x ∂GKEK.gibbs U ε)) +
        12 * (∫ x, rSq x ∂GKEK.gibbs U ε) := by
    calc
      _ = (∫ x, 3 * (pSq x + qSq x) ∂GKEK.gibbs U ε) +
          (∫ x, 12 * rSq x ∂GKEK.gibbs U ε) :=
        integral_add ((hpSqInt.add hqSqInt).const_mul 3) (hrSqInt.const_mul 12)
      _ = _ := by
        rw [integral_const_mul, integral_const_mul,
          integral_add hpSqInt hqSqInt]
  have hIntegralBound :
      ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε ≤
        3 * ((∫ x, pSq x ∂GKEK.gibbs U ε) + (∫ x, qSq x ∂GKEK.gibbs U ε)) +
          12 * (∫ x, rSq x ∂GKEK.gibbs U ε) := by
    calc
      _ ≤ ∫ x, 3 * (pSq x + qSq x) + 12 * rSq x ∂GKEK.gibbs U ε :=
        integral_mono hleftInt hsumInt hpointwise
      _ = _ := hRhsIntegral
  have hplusSmall : ∫ x, pSq x ∂GKEK.gibbs U ε < δ := by
    simpa [pSq] using (hK k (le_trans (le_max_left K j) hkK)).1
  have hminusSmall : ∫ x, qSq x ∂GKEK.gibbs U ε < δ := by
    simpa [qSq] using (hK k (le_trans (le_max_left K j) hkK)).2
  have hρSmall' : ∫ x, rSq x ∂GKEK.gibbs U ε < δ := by simpa [rSq] using hρsmall
  have hterms :
      3 * ((∫ x, pSq x ∂GKEK.gibbs U ε) + (∫ x, qSq x ∂GKEK.gibbs U ε)) +
        12 * (∫ x, rSq x ∂GKEK.gibbs U ε) < 18 * δ := by
    nlinarith [hplusSmall, hminusSmall, hρSmall']
  have hδsmall : 18 * δ < η := by dsimp [δ]; nlinarith [hη]
  have hsmall : ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε < η :=
    lt_of_le_of_lt hIntegralBound (lt_trans hterms hδsmall)
  have hnonneg : 0 ≤ ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε :=
    integral_nonneg_of_ae (ae_of_all _ fun x => sq_nonneg _)
  have hdist : dist (∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) 0 =
      ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  rw [hdist]
  exact hsmall

/-- Full family pointwise and strong Gibbs-L² penalty limit (the full penalty cauchy step in the
proof of Lemma (ca:lem:kinetic-weak-capacity)). -/
theorem kineticWeakCapacityFullPenaltyCauchy {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C :
    ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D
    : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (f : GKEK.Phase d → ℝ) (hk hkStar : {r : ℝ // 0 < r} →
    C(GKEK.Phase d, ℝ)) (hbound : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1) (hboundStar :
    ∀ k x, 0 ≤ (hkStar k).1 x ∧ (hkStar k).1 x ≤ 1) (wPlus wMinus wPlusStar wMinusStar
    varpi varpiStar : ℝ → ℝ → GKEK.Phase d → ℝ) (C CStar : ℝ) (hbarrier : ∀ k T, 0 < k →
    0 < T → ∀ x, 0 ≤ wPlus k T x ∧ wPlus k T x ≤ T * C ∧ 0 ≤ wMinus k T x ∧ wMinus k T x
    ≤ T * C ∧ 0 ≤ wPlusStar k T x ∧ wPlusStar k T x ≤ T * CStar ∧ 0 ≤ wMinusStar k T x ∧
    wMinusStar k T x ≤ T * CStar) (WPlus WMinus WPlusStar WMinusStar : ℝ → GKEK.Phase d
    → ℝ) (hfixedPoint : ∀ T, 0 < T → ∀ x, Tendsto (fun k : {r : ℝ // 0 < r} => wPlus k.1
    T x) atTop (𝓝 (WPlus T x)) ∧ Tendsto (fun k : {r : ℝ // 0 < r} => wMinus k.1 T x)
    atTop (𝓝 (WMinus T x)) ∧ Tendsto (fun k : {r : ℝ // 0 < r} => wPlusStar k.1 T x)
    atTop (𝓝 (WPlusStar T x)) ∧ Tendsto (fun k : {r : ℝ // 0 < r} => wMinusStar k.1 T x)
    atTop (𝓝 (WMinusStar T x))) (hfixedL2 : ∀ T, 0 < T → Tendsto (fun k : {r : ℝ // 0 <
    r} => ∫ x, (wPlus k.1 T x-WPlus T x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun k
    : {r : ℝ // 0 < r} => ∫ x, (wMinus k.1 T x-WMinus T x)^2 ∂GKEK.gibbs U ε) atTop (𝓝
    0) ∧ Tendsto (fun k : {r : ℝ // 0 < r} => ∫ x, (wPlusStar k.1 T x-WPlusStar T x)^2
    ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun k : {r : ℝ // 0 < r} => ∫ x, (wMinusStar
    k.1 T x-WMinusStar T x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) (hSplitCont : ∀ k, 0 < k →
    ContinuousOn (Function.uncurry (wPlus k)) (Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn
    (Function.uncurry (wMinus k)) (Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn (Function.uncurry
    (wPlusStar k)) (Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn (Function.uncurry (wMinusStar k))
    (Ioi 0 ×ˢ Set.univ)) (hLift : ∀ j k, 0 < j → j ≤ k.1 → ∀ T, 0 < T → ∀ x, |(hk k).1
    x-f x-wPlus k.1 T x+wMinus k.1 T x| ≤ varpi k.1 T x ∧ |(hkStar k).1 x-f x-wPlusStar
    k.1 T x+wMinusStar k.1 T x| ≤ varpiStar k.1 T x ∧ varpi k.1 T x ≤ varpi j T x ∧
    varpiStar k.1 T x ≤ varpiStar j T x) (hdecayCompact : ∀ j, 0 < j → ∀ K, IsCompact K
    → ∀ δ : ℝ, 0 < δ → ∃ T0, ∀ T, T0 ≤ T → ∀ x ∈ K, |varpi j T x| < δ ∧ |varpiStar j T
    x| < δ) (hdecayL2 : ∀ j, 0 < j → ∀ T, 0 < T → MemLp (varpi j T) (2 : ℝ≥0∞)
    (GKEK.gibbs U ε) ∧ MemLp (varpiStar j T) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ Tendsto (fun
    S => ∫ x, (varpi j S x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun S => ∫ x,
    (varpiStar j S x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) : ∃ h hStar : GKEK.Phase d → ℝ, (∀
    x, Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x) atTop (𝓝 (h x)) ∧ Tendsto (fun k
    : {r : ℝ // 0 < r} => (hkStar k).1 x) atTop (𝓝 (hStar x))) ∧ Tendsto (fun k : {r : ℝ
    // 0 < r} => ∫ x, ((hk k).1 x-h x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun k :
    {r : ℝ // 0 < r} => ∫ x, ((hkStar k).1 x-hStar x)^2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
    (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∀ x, 0 ≤ hStar x ∧ hStar x ≤ 1 := by
  classical
  have _hγ : 0 < γ := hγ
  have _hAB : Disjoint A.1 B.1 := hAB
  rcases hUconf with ⟨c, hc, Cconf, hCconf, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, Cconf, hc, hCconf, hconf⟩
  have hMass := (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
    hd U ε hε hUlip hU0 hConf).1
  have hfinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hMass
  have hforward := kineticWeakCapacityOnePointwiseLimit hk hbound f wPlus wMinus
    WPlus WMinus varpi
    (fun T hT x => ⟨(hfixedPoint T hT x).1, (hfixedPoint T hT x).2.1⟩)
    (fun j k hj hjk T hT x =>
      ⟨(hLift j k hj hjk T hT x).1, (hLift j k hj hjk T hT x).2.2.1⟩)
    (fun j hj K hK δ hδ => by
      obtain ⟨T0, hT0⟩ := hdecayCompact j hj K hK δ hδ
      exact ⟨T0, fun T hT x hx => (hT0 T hT x hx).1⟩)
  have hstar := kineticWeakCapacityOnePointwiseLimit hkStar hboundStar f
    wPlusStar wMinusStar WPlusStar WMinusStar varpiStar
    (fun T hT x => ⟨(hfixedPoint T hT x).2.2.1, (hfixedPoint T hT x).2.2.2⟩)
    (fun j k hj hjk T hT x =>
      ⟨(hLift j k hj hjk T hT x).2.1, (hLift j k hj hjk T hT x).2.2.2⟩)
    (fun j hj K hK δ hδ => by
      obtain ⟨T0, hT0⟩ := hdecayCompact j hj K hK δ hδ
      exact ⟨T0, fun T hT x hx => (hT0 T hT x hx).2⟩)
  rcases hforward with ⟨h, hhlim, hhbound⟩
  rcases hstar with ⟨hStar, hStarLim, hStarBound⟩
  have hforwardL2 := kineticWeakCapacityOneL2Limit U ε hfinite hk hbound f
    wPlus wMinus C
    (fun k T hk hT x =>
      ⟨(hbarrier k T hk hT x).1, (hbarrier k T hk hT x).2.1,
        (hbarrier k T hk hT x).2.2.1, (hbarrier k T hk hT x).2.2.2.1⟩)
    WPlus WMinus
    (fun T hT x => ⟨(hfixedPoint T hT x).1, (hfixedPoint T hT x).2.1⟩)
    (fun T hT => ⟨(hfixedL2 T hT).1, (hfixedL2 T hT).2.1⟩)
    (fun k hk => ⟨(hSplitCont k hk).1, (hSplitCont k hk).2.1⟩)
    varpi
    (fun j k hj hjk T hT x =>
      ⟨(hLift j k hj hjk T hT x).1, (hLift j k hj hjk T hT x).2.2.1⟩)
    (fun j hj T hT =>
      ⟨(hdecayL2 j hj T hT).1, (hdecayL2 j hj T hT).2.2.1⟩)
    h hhlim hhbound
  have hstarL2 := kineticWeakCapacityOneL2Limit U ε hfinite hkStar hboundStar f
    wPlusStar wMinusStar CStar
    (fun k T hk hT x =>
      ⟨(hbarrier k T hk hT x).2.2.2.2.1,
        (hbarrier k T hk hT x).2.2.2.2.2.1,
        (hbarrier k T hk hT x).2.2.2.2.2.2.1,
        (hbarrier k T hk hT x).2.2.2.2.2.2.2⟩)
    WPlusStar WMinusStar
    (fun T hT x => ⟨(hfixedPoint T hT x).2.2.1, (hfixedPoint T hT x).2.2.2⟩)
    (fun T hT => ⟨(hfixedL2 T hT).2.2.1, (hfixedL2 T hT).2.2.2⟩)
    (fun k hk => ⟨(hSplitCont k hk).2.2.1, (hSplitCont k hk).2.2.2⟩)
    varpiStar
    (fun j k hj hjk T hT x =>
      ⟨(hLift j k hj hjk T hT x).2.1, (hLift j k hj hjk T hT x).2.2.2⟩)
    (fun j hj T hT =>
      ⟨(hdecayL2 j hj T hT).2.1, (hdecayL2 j hj T hT).2.2.2⟩)
    hStar hStarLim hStarBound
  exact ⟨h, hStar, fun x => ⟨hhlim x, hStarLim x⟩, hforwardL2, hstarL2,
    hhbound, hStarBound⟩

end GKEK.Internal.Capacity

end
