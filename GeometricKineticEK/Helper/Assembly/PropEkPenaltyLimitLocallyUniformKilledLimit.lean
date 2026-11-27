/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitPositiveTimeRegularity
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitFixedTimeStrongConvergence

/-! # Locally uniform convergence of the killed evolution -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GKEK.Internal.Assembly

private theorem penaltyLimitLocallyUniformTerminalClosed {d : ℕ}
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

private theorem penaltyLimitLocallyUniformGibbsDensityMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (ε : ℝ)
    (hU : GKEK.Standing U qa qb) :
    Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
  have hUcont : Continuous U := hU.lip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  unfold GKEK.gibbsDensity
  exact ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.comp (hham.neg.div_const ε)).measurable

private theorem penaltyLimitLocallyUniformGibbsDensityNeZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d) :
    ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
  apply ENNReal.ofReal_ne_zero_iff.mpr
  simp [GKEK.gibbsDensity, Real.exp_pos]

private theorem penaltyLimitLocallyUniformHolderEquicontinuous
    {ι X : Type*} [PseudoMetricSpace X]
    (F : ι → X → ℝ) (K : Set X) (α C : ℝ)
    (hα : 0 < α)
    (hHolder : ∀ i x y, x ∈ K → y ∈ K →
      |F i x - F i y| ≤ C * dist x y ^ α) :
    EquicontinuousOn F K := by
  intro x hx
  rw [equicontinuousWithinAt_iff_pair hx]
  intro V hV
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.mp hV
  have hpow : ContinuousAt (fun s : ℝ => C * s ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  have hevent : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), C * s ^ α < δ := by
    have hval : C * (0 : ℝ) ^ α < δ := by
      rw [Real.zero_rpow (ne_of_gt hα), mul_zero]
      exact hδ
    exact hpow.eventually (Iio_mem_nhds hval)
  obtain ⟨η, hη, hηbound⟩ := Metric.eventually_nhds_iff.mp hevent
  let r : ℝ := η / 3
  have hr : 0 < r := by dsimp [r]; linarith
  refine ⟨Metric.ball x r ∩ K, ?_, ?_⟩
  · rw [nhdsWithin, Filter.mem_inf_iff]
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, K,
      Filter.mem_principal_self K, rfl⟩
  · intro y hy y' hy' i
    have hyK : y ∈ K := hy.2
    have hy'K : y' ∈ K := hy'.2
    have hyx : dist y x < r := Metric.mem_ball.mp hy.1
    have hy'x : dist y' x < r := Metric.mem_ball.mp hy'.1
    have hdist : dist y y' < η := by
      calc
        dist y y' ≤ dist y x + dist x y' := dist_triangle y x y'
        _ < r + r := add_lt_add hyx (by simpa [dist_comm] using hy'x)
        _ = 2 * r := by ring
        _ < η := by dsimp [r]; linarith
    have hpower : C * dist y y' ^ α < δ := by
      apply hηbound
      simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist y y')]
        using hdist
    apply hδV
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hHolder i y y' hyK hy'K) hpower

private theorem penaltyLimitLocallyUniformGoodAes {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (t : ℝ) (ht : 0 < t) :
    ∀ᵐ x ∂volume,
      Filter.Tendsto (fun k : {k : ℝ // 0 < k} => w ε k.1 t x) atTop
        (nhds (GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)) := by
  have hGibbs := penaltyLimitFixedTimeSelectedLimit U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw t ht
  rw [GKEK.gibbs] at hGibbs
  have hden := penaltyLimitLocallyUniformGibbsDensityMeasurable U qa qb ε hU
  have hvol := (MeasureTheory.ae_withDensity_iff hden).mp hGibbs
  filter_upwards [hvol] with x hx
  exact hx (penaltyLimitLocallyUniformGibbsDensityNeZero U ε x)

private theorem penaltyLimitLocallyUniformPointwiseTendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ Bᶜ,
      Filter.Tendsto (fun k : {k : ℝ // 0 < k} => w ε k.1 z.1 z.2) atTop
        (nhds (Filter.limUnder atTop (fun k : {k : ℝ // 0 < k} =>
          w ε k.1 z.1 z.2))) := by
  intro z hz
  rcases hz with ⟨ht, hx⟩
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi (0 : ℝ) ×ˢ Bᶜ
  have hDclosed : IsClosed B := penaltyLimitLocallyUniformTerminalClosed U lam qb B hB
  have hDopen : IsOpen D := isOpen_Ioi.prod hDclosed.isOpen_compl
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hDopen z ⟨ht, hx⟩
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let K : Set (ℝ × GKEK.Phase d) := Metric.closedBall z r
  have hKcompact : IsCompact K := isCompact_closedBall z r
  have hKsub : K ⊆ D := by
    intro z' hz'
    apply hball
    have hdist : dist z' z ≤ r := hz'
    have hdist' : dist z' z < R := by dsimp [r] at *; linarith
    simpa [Metric.mem_ball, dist_comm] using hdist'
  obtain ⟨α, C, hα, hC, hHolder⟩ :=
    penaltyLimitPositiveTimeRegularity U qa qb hU γ ε hγ hε lam hlevel B hB w hw
      K hKcompact hKsub
  let F : {k : ℝ // 0 < k} → ℝ := fun k => w ε k.1 z.1 z.2
  have hpow : ContinuousAt (fun s : ℝ => C * s ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  have hgood := penaltyLimitLocallyUniformGoodAes U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw z.1 ht
  have hgoodNull : volume {y | ¬ Filter.Tendsto
      (fun k : {k : ℝ // 0 < k} => w ε k.1 z.1 y) atTop
      (nhds (GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y))} = 0 :=
    (MeasureTheory.ae_iff.mp hgood)
  have hCauchy : Cauchy (Filter.map F atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.atTop_neBot.map F, ?_⟩
    intro δ hδ
    have hsmall : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), C * s ^ α < δ / 3 := by
      have hval : C * (0 : ℝ) ^ α < δ / 3 := by
        simp [Real.zero_rpow, ne_of_gt hα]
        linarith
      exact hpow.eventually (Iio_mem_nhds hval)
    obtain ⟨η₀, hη₀, hηbound⟩ := Metric.eventually_nhds_iff.mp hsmall
    let η : ℝ := min η₀ (r / 2)
    have hη : 0 < η := lt_min hη₀ (by dsimp [r]; linarith)
    let S : Set (GKEK.Phase d) := (fun y => (z.1, y)) ⁻¹' Metric.ball z η
    have hsliceCont : Continuous (fun y : GKEK.Phase d => (z.1, y)) :=
      continuous_const.prodMk continuous_id
    have hballOpen : IsOpen (Metric.ball z η) := Metric.isOpen_ball
    have hSopen : IsOpen S := hballOpen.preimage hsliceCont
    have hxS : z.2 ∈ S := by
      simp [S, Metric.mem_ball, dist_self, hη]
    have hSpos : 0 < volume S := hSopen.measure_pos volume ⟨z.2, hxS⟩
    have hy : ∃ y ∈ S, Filter.Tendsto
        (fun k : {k : ℝ // 0 < k} => w ε k.1 z.1 y) atTop
          (nhds (GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y)) := by
      by_contra hnone
      have hsub : S ⊆ {y | ¬ Filter.Tendsto
          (fun k : {k : ℝ // 0 < k} => w ε k.1 z.1 y) atTop
            (nhds (GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y))} := by
        intro y hyS
        by_contra hgood
        exact hnone ⟨y, hyS, not_not.mp hgood⟩
      have hzero := MeasureTheory.measure_mono_null hsub hgoodNull
      exact (ne_of_gt hSpos) hzero
    obtain ⟨y, hyS, hyGood⟩ := hy
    have hyDist : dist z (z.1, y) < η := by
      simpa [S, Metric.mem_ball, dist_comm] using hyS
    have hyK : (z.1, y) ∈ K := by
      change dist (z.1, y) z ≤ r
      rw [dist_comm]
      have hηr : η ≤ r := by
        dsimp [η]
        exact le_trans (min_le_right η₀ _) (by dsimp [r]; linarith)
      exact le_of_lt (lt_of_lt_of_le hyDist hηr)
    have hzK : z ∈ K := by
      change dist z z ≤ r
      simp [hr.le]
    have hnear : ∀ k : {k : ℝ // 0 < k},
        |w ε k.1 z.1 z.2 - w ε k.1 z.1 y| < δ / 3 := by
      intro k
      have hb := hHolder k z (z.1, y) hzK hyK
      have hpow' : C * dist z (z.1, y) ^ α < δ / 3 := by
        apply hηbound
        have hd : dist z (z.1, y) < η₀ := lt_of_lt_of_le hyDist (min_le_left η₀ (r / 2))
        simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist z (z.1, y))]
          using hd
      exact lt_of_le_of_lt hb hpow'
    have hconv := (Metric.tendsto_nhds.mp hyGood) (δ / 6) (by linarith)
    have hevent : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
        |w ε k.1 z.1 y - GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y| < δ / 6 := by
      simpa [Real.dist_eq] using hconv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
    let A : Set ℝ := F '' Set.Ici N
    refine ⟨A, ?_, ?_⟩
    · rw [Filter.mem_map]
      apply Filter.mem_of_superset (Filter.Ici_mem_atTop N)
      intro k hk
      exact ⟨k, hk, rfl⟩
    · intro a ha b hb
      rcases ha with ⟨k, hk, rfl⟩
      rcases hb with ⟨l, hl, rfl⟩
      have hmiddle : |w ε k.1 z.1 y - w ε l.1 z.1 y| < δ / 3 := by
        calc
          |w ε k.1 z.1 y - w ε l.1 z.1 y| ≤
              |w ε k.1 z.1 y - GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y| +
                |GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y -
                  w ε l.1 z.1 y| := abs_sub_le _ _ _
          _ = |w ε k.1 z.1 y - GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y| +
                |w ε l.1 z.1 y - GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y| := by
            exact congrArg (fun q : ℝ =>
              |w ε k.1 z.1 y - GKEK.Internal.Assembly.selectedKilledEvolution w ε z.1 y| + q)
              (abs_sub_comm _ _)
          _ < δ / 6 + δ / 6 := add_lt_add (hN k hk) (hN l hl)
          _ = δ / 3 := by ring
      have hleft := hnear k
      have hright : |w ε l.1 z.1 y - w ε l.1 z.1 z.2| < δ / 3 := by
        simpa [abs_sub_comm] using hnear l
      have hpairs : |w ε k.1 z.1 z.2 - w ε l.1 z.1 z.2| < δ := by
        calc
          |w ε k.1 z.1 z.2 - w ε l.1 z.1 z.2| ≤
              |w ε k.1 z.1 z.2 - w ε k.1 z.1 y| +
                |w ε k.1 z.1 y - w ε l.1 z.1 z.2| := abs_sub_le _ _ _
          _ ≤ |w ε k.1 z.1 z.2 - w ε k.1 z.1 y| +
                (|w ε k.1 z.1 y - w ε l.1 z.1 y| +
                  |w ε l.1 z.1 y - w ε l.1 z.1 z.2|) := by
            gcongr
            exact abs_sub_le _ _ _
          _ < δ / 3 + (δ / 3 + δ / 3) := by gcongr
          _ = δ := by ring
      simpa [F, Real.dist_eq] using hpairs
  obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.mp hCauchy
  have hlim : Filter.limUnder atTop F = a := ha.limUnder_eq
  rw [hlim]
  exact ha

private theorem penaltyLimitLocallyUniformHolderEquicontinuousAt
    {ι X : Type*} [PseudoMetricSpace X]
    (F : ι → X → ℝ) (z : X) (r α C : ℝ)
    (hr : 0 < r) (hα : 0 < α)
    (hHolder : ∀ i x y, x ∈ Metric.closedBall z r → y ∈ Metric.closedBall z r →
      |F i x - F i y| ≤ C * dist x y ^ α) :
    EquicontinuousAt F z := by
  rw [equicontinuousAt_iff_pair]
  intro V hV
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.mp hV
  have hpow : ContinuousAt (fun s : ℝ => C * s ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  have hevent : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), C * s ^ α < δ := by
    have hval : C * (0 : ℝ) ^ α < δ := by
      rw [Real.zero_rpow (ne_of_gt hα), mul_zero]
      exact hδ
    exact hpow.eventually (Iio_mem_nhds hval)
  obtain ⟨η₀, hη₀, hηbound⟩ := Metric.eventually_nhds_iff.mp hevent
  let η : ℝ := min (η₀ / 3) (r / 3)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  refine ⟨Metric.ball z η, Metric.ball_mem_nhds z hη, ?_⟩
  intro x hx y hy i
  have hxz : dist x z < η := Metric.mem_ball.mp hx
  have hyz : dist y z < η := Metric.mem_ball.mp hy
  have hxK : x ∈ Metric.closedBall z r := by
    apply Metric.mem_closedBall.mpr
    exact le_trans (le_of_lt hxz) (le_trans (min_le_right (η₀ / 3) (r / 3)) (by linarith))
  have hyK : y ∈ Metric.closedBall z r := by
    apply Metric.mem_closedBall.mpr
    exact le_trans (le_of_lt hyz) (le_trans (min_le_right (η₀ / 3) (r / 3)) (by linarith))
  have hdist : dist x y < η₀ := by
    calc
      dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < η + η := add_lt_add hxz (by simpa [dist_comm] using hyz)
      _ ≤ η₀ / 3 + η₀ / 3 :=
        add_le_add (min_le_left (η₀ / 3) (r / 3)) (min_le_left (η₀ / 3) (r / 3))
      _ < η₀ := by linarith
  have hpow' : C * dist x y ^ α < δ := by
    apply hηbound
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)] using hdist
  apply hδV
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hHolder i x y hxK hyK) hpow'

/-- The locally uniform killed limit step in the proof of Proposition (prop:ek-penalty-limit): the
killed solutions converge locally uniformly on positive-time exterior compacta to one continuous
representative of the fixed-time limit. -/
theorem penaltyLimitLocallyUniformKilled {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∃ wε : ℝ → GKEK.Phase d → ℝ,
      ContinuousOn (Function.uncurry wε) (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) ∧
      ∀ K, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Bᶜ →
        ∀ δ > 0, ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
          ∀ z ∈ K, |w ε k.1 z.1 z.2 - wε z.1 z.2| < δ := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi (0 : ℝ) ×ˢ Bᶜ
  let wε : ℝ → GKEK.Phase d → ℝ := fun t x =>
    Filter.limUnder atTop (fun k : {k : ℝ // 0 < k} => w ε k.1 t x)
  let F : {k : ℝ // 0 < k} → (ℝ × GKEK.Phase d) → ℝ :=
    fun k z => w ε k.1 z.1 z.2
  have hpoint : ∀ z ∈ D, Filter.Tendsto (F · z) atTop (nhds (Function.uncurry wε z)) := by
    intro z hz
    simpa [F, wε, Function.uncurry] using
      penaltyLimitLocallyUniformPointwiseTendsto U qa qb hU γ ε hγ hε
        lam hlevel B hB w hw z hz
  have hDclosed : IsClosed B := penaltyLimitLocallyUniformTerminalClosed U lam qb B hB
  have hDopen : IsOpen D := isOpen_Ioi.prod hDclosed.isOpen_compl
  have hEquicontAt : ∀ z ∈ D, EquicontinuousAt F z := by
    intro z hz
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hDopen z hz
    let r : ℝ := R / 2
    have hr : 0 < r := by dsimp [r]; linarith
    let K : Set (ℝ × GKEK.Phase d) := Metric.closedBall z r
    have hKcompact : IsCompact K := isCompact_closedBall z r
    have hKsub : K ⊆ D := by
      intro z' hz'
      apply hball
      have hdist : dist z' z ≤ r := hz'
      have hdist' : dist z' z < R := by dsimp [r] at *; linarith
      simpa [Metric.mem_ball, dist_comm] using hdist'
    obtain ⟨α, C, hα, hC, hHolder⟩ :=
      penaltyLimitPositiveTimeRegularity U qa qb hU γ ε hγ hε lam hlevel B hB w hw
        K hKcompact hKsub
    exact penaltyLimitLocallyUniformHolderEquicontinuousAt F z r α C hr hα
      (by simpa [F, K] using hHolder)
  have hcontinuous : ContinuousOn (Function.uncurry wε) D := by
    intro z hz
    exact Filter.Tendsto.continuousWithinAt_of_equicontinuousWithinAt
      hpoint (hpoint z hz) ((hEquicontAt z hz).equicontinuousWithinAt D)
  refine ⟨wε, hcontinuous, ?_⟩
  intro K hK hKD δ hδ
  obtain ⟨α, C, hα, hC, hHolder⟩ :=
    penaltyLimitPositiveTimeRegularity U qa qb hU γ ε hγ hε lam hlevel B hB w hw
      K hK hKD
  have hEquicont : EquicontinuousOn F K :=
    penaltyLimitLocallyUniformHolderEquicontinuous F K α C hα (by
      intro k z z' hz hz'
      simpa [F] using hHolder k z z' hz hz')
  let 𝔖 : Set (Set (ℝ × GKEK.Phase d)) := {K}
  have hcompact : ∀ K' ∈ 𝔖, IsCompact K' := by
    intro K' hK'
    have hEq : K' = K := by simpa [𝔖] using hK'
    rw [hEq]
    exact hK
  have heq : ∀ K' ∈ 𝔖, EquicontinuousOn F K' := by
    intro K' hK'
    have hEq : K' = K := by simpa [𝔖] using hK'
    rw [hEq]
    exact hEquicont
  have hpi : Filter.Tendsto ((⋃₀ 𝔖).domRestrict ∘ F) atTop
      (nhds ((⋃₀ 𝔖).domRestrict (Function.uncurry wε))) := by
    have hpiK : Filter.Tendsto (fun (k : {k : ℝ // 0 < k}) (z : K) => F k z) atTop
        (nhds (fun z : K => Function.uncurry wε z)) := by
      rw [tendsto_pi_nhds]
      intro z
      exact hpoint z.1 (hKD z.2)
    dsimp [𝔖]
    rw [Set.sUnion_singleton]
    change Filter.Tendsto (fun (k : {k : ℝ // 0 < k}) (z : K) => F k z) atTop
      (nhds (fun z : K => Function.uncurry wε z))
    exact hpiK
  have hUF :=
    (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' hcompact heq atTop
      (Function.uncurry wε)).2 hpi
  have hUF' := UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp hUF
  have hUniform : TendstoUniformlyOn F (Function.uncurry wε) atTop K := by
    have h := hUF' K (by simp [𝔖])
    change TendstoUniformlyOn
      (fun k z => UniformOnFun.toFun 𝔖 (UniformOnFun.ofFun 𝔖 (F k)) z)
      (fun z => UniformOnFun.toFun 𝔖 (UniformOnFun.ofFun 𝔖 (Function.uncurry wε)) z)
      atTop K at h
    simpa only [UniformOnFun.toFun_ofFun] using h
  have hdist := Metric.tendstoUniformlyOn_iff.mp hUniform δ hδ
  filter_upwards [hdist] with k hk
  intro z hz
  have h := hk z hz
  simpa [Real.dist_eq, abs_sub_comm, F, Function.uncurry] using h

end GKEK.Internal.Assembly

end
