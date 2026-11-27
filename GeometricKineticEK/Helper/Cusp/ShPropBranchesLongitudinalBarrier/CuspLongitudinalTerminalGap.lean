/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Longitudinal clearance from cusp terminals

The longitudinal barrier step in the proof of Proposition (sh:prop:branches), following the
potential-gap argument in equation (sh:eq:tube). -/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Cusp

private theorem cuspLongitudinalPotentialGapInterval {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (lam : ℝ) (hlam : lam < geo.height) :
    ∃ r : ℝ, 0 < r ∧ r < geo.radius ∧
      ∀ t ∈ Icc 0 r,
        geo.unstable t ≤ geo.saddleRadius ∧
          geo.unstable t + geo.modulus (geo.unstable t) < geo.height - lam := by
  have hgap : 0 < geo.height - lam := sub_pos.mpr hlam
  let b : ℝ := min geo.saddleRadius ((geo.height - lam) * 8 / 9)
  have hb : 0 < b := by
    dsimp [b]
    apply lt_min geo.saddleRadius_pos
    positivity
  have hfcontinuous : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, geo.unstable t ∈ Iio b :=
    hfcontinuous.continuousAt.eventually
      (Iio_mem_nhds (by rw [geo.unstable_zero]; exact hb))
  obtain ⟨r₀, hr₀, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let r : ℝ := min (geo.radius / 2) (r₀ / 2)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith [geo.radius_pos]) (by linarith [hr₀])
  have hrradius : r < geo.radius := by
    dsimp [r]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [geo.radius_pos])
  have hrr₀ : r < r₀ := by
    dsimp [r]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hr₀])
  refine ⟨r, hr, hrradius, ?_⟩
  intro t ht
  have hdist : dist t 0 < r₀ := by
    simpa [Real.dist_eq, abs_of_nonneg ht.1] using lt_of_le_of_lt ht.2 hrr₀
  have hft : geo.unstable t < b := hnear hdist
  have hftSaddle : geo.unstable t ≤ geo.saddleRadius :=
    le_of_lt (lt_of_lt_of_le hft (min_le_left _ _))
  have hftGap : geo.unstable t < (geo.height - lam) * 8 / 9 :=
    lt_of_lt_of_le hft (min_le_right _ _)
  have hmod := geo.modulus_eighth (geo.unstable t)
    ⟨geo.unstable_nonneg t, hftSaddle⟩
  refine ⟨hftSaddle, ?_⟩
  linarith

/-- The longitudinal barrier step in the proof of Proposition (sh:prop:branches): a fixed positive
longitudinal slab over the closed transverse well has potential strictly above the terminal level,
so its phase points avoid both terminals. -/
theorem cuspLongitudinalTerminalGap {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) {lam : ℝ} (hlam : lam < geo.height)
    {A B : Set (Phase d)} (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc 0 r,
      ∀ y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius), ∀ p v,
        cuspChartPhase geo.chart s y p v ∉ A ∪ B := by
  obtain ⟨r, hr, hrradius, hsmall⟩ := cuspLongitudinalPotentialGapInterval geo lam hlam
  refine ⟨r, hr, ?_⟩
  intro s hs y hy p v
  have hGcontinuous : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hGclosed : IsClosed {y | geo.transverse y ≤ geo.saddleRadius} :=
    isClosed_le hGcontinuous continuous_const
  have hYsubset : cuspTransverseWell geo.transverse geo.saddleRadius ⊆
      {y | geo.transverse y ≤ geo.saddleRadius} := by
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact le_of_lt hy
  have hYbound : 0 ≤ geo.transverse y ∧ geo.transverse y ≤ geo.saddleRadius := by
    refine ⟨geo.transverse_nonneg y, ?_⟩
    exact closure_minimal hYsubset hGclosed hy
  have hYdomain : y ∈ geo.transverseDomain := by
    have hsub : cuspTransverseWell geo.transverse geo.saddleRadius ⊆
        {y | geo.transverse y < geo.compactRadius} := by
      intro z hz
      exact lt_of_lt_of_le hz geo.saddleRadius_le
    exact geo.compactSublevel_subset ((closure_mono hsub) hy)
  have hsSplit : s ∈ Ioo (-geo.radius) geo.radius := by
    exact ⟨by linarith [hs.1, geo.radius_pos], lt_of_le_of_lt hs.2 hrradius⟩
  have hsplit := geo.split s hsSplit y hYdomain
  have hmodY := geo.modulus_eighth (geo.transverse y) hYbound
  have hmodS := geo.modulus_eighth (geo.unstable s)
    ⟨geo.unstable_nonneg s, (hsmall s hs).1⟩
  have hpotential : lam < U (geo.chart.symm (WithLp.toLp 2 (s, y))) := by
    have hbase := (abs_le.mp hsplit).1
    have hlower : geo.height - geo.unstable s - geo.modulus (geo.unstable s) +
        (geo.transverse y - geo.modulus (geo.transverse y)) ≤
        U (geo.chart.symm (WithLp.toLp 2 (s, y))) := by
      linarith
    have htransNonneg : 0 ≤ geo.transverse y - geo.modulus (geo.transverse y) := by
      linarith
    have hgap := (hsmall s hs).2
    linarith
  have hphaseq : (cuspChartPhase geo.chart s y p v).q =
      geo.chart.symm (WithLp.toLp 2 (s, y)) := by
    simp [cuspChartPhase, Phase.q, Phase.mk]
  have hhamLower : U (geo.chart.symm (WithLp.toLp 2 (s, y))) ≤
      GKEK.ham U (cuspChartPhase geo.chart s y p v) := by
    rw [GKEK.ham, hphaseq]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))
  have hUham : lam < GKEK.ham U (cuspChartPhase geo.chart s y p v) :=
    lt_of_lt_of_le hpotential hhamLower
  intro hterm
  rcases hterm with htermA | htermB
  · have hwell := hA.2 htermA
    have hham : GKEK.ham U (cuspChartPhase geo.chart s y p v) ≤ lam := by
      have hset : cuspChartPhase geo.chart s y p v ∈
          {x : Phase d | GKEK.ham U x ≤ lam} := by
        change cuspChartPhase geo.chart s y p v ∈
          connectedComponentIn {x : Phase d | GKEK.ham U x ≤ lam} (Phase.mk qa 0) at hwell
        exact connectedComponentIn_subset {x : Phase d | GKEK.ham U x ≤ lam}
          (Phase.mk qa 0) hwell
      exact hset
    exact (not_lt_of_ge hham) hUham
  · have hwell := hB.2 htermB
    have hham : GKEK.ham U (cuspChartPhase geo.chart s y p v) ≤ lam := by
      have hset : cuspChartPhase geo.chart s y p v ∈
          {x : Phase d | GKEK.ham U x ≤ lam} := by
        change cuspChartPhase geo.chart s y p v ∈
          connectedComponentIn {x : Phase d | GKEK.ham U x ≤ lam} (Phase.mk qb 0) at hwell
        exact connectedComponentIn_subset {x : Phase d | GKEK.ham U x ≤ lam}
          (Phase.mk qb 0) hwell
      exact hset
    exact (not_lt_of_ge hham) hUham

end GKEK.Internal.Cusp

end
