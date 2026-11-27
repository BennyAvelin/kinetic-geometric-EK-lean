/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimates
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionKilledData
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Ordered limits for the killed-time selection -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Laplacian Distributions

namespace GKEK.Internal.Assembly

/-- Helper for the ordered limits step in the proof of equation (eq:ek-t-selection): extract the
positive dimension and a normalized confinement bound from `Standing`. -/
theorem tSelectionOrderedLimitsStandingData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) :
    1 ≤ d ∧ GKEK.Internal.Cauchy.QuadraticallyConfined U ∧
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
  rcases hU.coercive with ⟨c, hc, C, hconf⟩
  let C' : ℝ := max C 0
  have hconf' : ∀ q, c * ‖q‖ ^ 2 - C' ≤ U q := by
    intro q
    have hC : C ≤ C' := le_max_left _ _
    dsimp [C']
    linarith [hconf q]
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  exact ⟨hd, ⟨c, C', hc, le_max_right _ _, hconf'⟩,
    ⟨c, C', hc, le_max_right _ _, hconf'⟩⟩

/-- Helper for the ordered limits step in the proof of equation (eq:ek-t-selection): an admissible
tilted terminal is measurable. -/
theorem tSelectionOrderedLimitsTerminalMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) :
    MeasurableSet B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hBeq⟩
  rw [hBeq]
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hqdiff : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hθc : Continuous (fun _ : GKEK.Phase d => θ) := continuous_const
  have htilt : Continuous (fun x : GKEK.Phase d => θ • (x.q - qb)) :=
    hθc.smul hqdiff
  have hpTilt : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add htilt
  have henergy : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) := by
    exact (continuous_norm.comp hqdiff).pow 2 |>.add
      ((continuous_norm.comp hpTilt).pow 2)
  exact (isClosed_le henergy continuous_const).measurableSet

private theorem tSelectionOrderedLimitsIntervalIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (B : Set (GKEK.Phase d))
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ (k : ℝ), 0 < k → GKEK.IsPenalizedSolution U γ ε B k (w k))
    (k : ℝ) (hk : 0 < k) (t : ℝ≥0) (x : GKEK.Phase d) :
    IntervalIntegrable (fun s => w k s x) volume 0 (t : ℝ) := by
  rcases hw k hk with ⟨hmeas, hbdd, _, _, _, _, _⟩
  rcases hbdd with ⟨C, hbound⟩
  have hmeasSection : Measurable (fun s : ℝ => w k s x) := by
    exact hmeas.comp (measurable_id.prodMk measurable_const)
  have hIntOn : IntegrableOn (fun s : ℝ => w k s x) (Ioc 0 (t : ℝ)) volume := by
    apply Measure.integrableOn_of_bounded (μ := volume) (s := Ioc 0 (t : ℝ))
      (M := C)
    · apply ne_of_lt
      have hsub : Ioc 0 (t : ℝ) ⊆ Icc 0 (t : ℝ) := Ioc_subset_Icc_self
      exact lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top
    · exact hmeasSection.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change ‖w k s x‖ ≤ C
      rw [Real.norm_eq_abs]
      exact hbound s (le_of_lt hs.1) x
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).2 hIntOn

private theorem tSelectionOrderedLimitsIntegralOrder {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (B : Set (GKEK.Phase d))
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ (k : ℝ), 0 < k → GKEK.IsPenalizedSolution U γ ε B k (w k))
    (hRange : ∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t → ∀ x,
      0 ≤ w k t x ∧ w k t x ≤ 1)
    (k : ℝ) (hk : 0 < k) (t₁ t₂ : ℝ≥0) (ht : t₁ ≤ t₂)
    (x : GKEK.Phase d) :
    (∫ s in (0 : ℝ)..(t₁ : ℝ), w k s x) ≤
      ∫ s in (0 : ℝ)..(t₂ : ℝ), w k s x := by
  have hInt := tSelectionOrderedLimitsIntervalIntegrable U γ ε B w hw k hk t₂ x
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (t₂ : ℝ))]
      (fun s => w k s x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hRange k hk s hs.1 x).1
  exact intervalIntegral.integral_mono_interval le_rfl t₁.2 ht hnonneg hInt

private theorem tSelectionOrderedLimitsTimeAEPos {d : ℕ}
    (w : ℝ → ℝ → GKEK.Phase d → ℝ) (k : ℝ) (t : ℝ≥0)
    (hRange : ∀ (s : ℝ), 0 < s → ∀ x, 0 ≤ w k s x) (x : GKEK.Phase d) :
    0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) (t : ℝ))] (fun s => w k s x) := by
  change ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (t : ℝ)), 0 ≤ w k s x
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with s hs hst
  exact hRange s (lt_of_le_of_ne hst.1 (Ne.symm hs)) x

/-- Helper for the ordered limits step in the proof of equation (eq:ek-t-selection): a continuous
function that is nonnegative Gibbs-a.e. is nonnegative everywhere, since the Gibbs density is
strictly positive and every nonempty open subset of phase space has positive volume. -/
private theorem tSelectionOrderedLimitsContinuousNonnegativeOfGibbsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hf : Continuous f)
    (hAE : 0 ≤ᵐ[GKEK.gibbs U ε] f) : ∀ x, 0 ≤ f x := by
  have hDensityMeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    have hexp : Measurable (fun x : GKEK.Phase d =>
        Real.exp (-GKEK.ham U x / ε)) :=
      (Real.continuous_exp.comp (hham.neg.div_const ε)).measurable
    have hden : Measurable (GKEK.gibbsDensity U ε) := by
      change Measurable (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
      exact hexp
    exact ENNReal.measurable_ofReal.comp hden
  have hDensityNe (x : GKEK.Phase d) :
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    simpa [GKEK.gibbsDensity] using Real.exp_pos (-GKEK.ham U x / ε)
  have hAEvolume : 0 ≤ᵐ[volume] f := by
    have hAEwith : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal
        (GKEK.gibbsDensity U ε x)), 0 ≤ f x := by
      change ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x at hAE
      simpa [GKEK.gibbs, GKEK.gibbsDensity] using hAE
    have hAE' := (ae_withDensity_iff hDensityMeas).mp hAEwith
    filter_upwards [hAE'] with x hx
    exact hx (hDensityNe x)
  intro x
  by_contra hx
  have hxneg : f x < 0 := lt_of_not_ge hx
  let S : Set (GKEK.Phase d) := {y | f y < 0}
  have hSopen : IsOpen S := isOpen_lt hf continuous_const
  have hxS : x ∈ S := hxneg
  have hSpos : 0 < volume S := hSopen.measure_pos volume ⟨x, hxS⟩
  have hSzero : volume S = 0 := by
    have hnot : ∀ᵐ y ∂volume, y ∉ S := by
      filter_upwards [hAEvolume] with y hy
      exact not_lt.mpr hy
    simpa [S, ae_iff] using hnot
  exact (ne_of_gt hSpos) hSzero

/-- The pointwise range and penalty-order clauses of the ordered limits step in the proof of
equation (eq:ek-t-selection), follow from the corresponding Gibbs-a.e. slice comparisons by the
continuous representatives in `IsPenalizedSolution`. -/
private theorem tSelectionOrderedLimitsPointwiseClausesOfGibbsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hUlip : LocallyLipschitz U)
    (B : Set (GKEK.Phase d))
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ (k : ℝ), 0 < k → GKEK.IsPenalizedSolution U γ ε B k (w k))
    (hLowerAE : ∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t →
      0 ≤ᵐ[GKEK.gibbs U ε] (w k t))
    (hUpperAE : ∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t →
      (w k t) ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1))
    (hOrderAE : ∀ (k₁ k₂ : ℝ), 0 < k₁ → k₁ ≤ k₂ → ∀ (t : ℝ), 0 < t →
      (w k₂ t) ≤ᵐ[GKEK.gibbs U ε] (w k₁ t)) :
    (∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t → ∀ x, 0 ≤ w k t x ∧ w k t x ≤ 1) ∧
    (∀ (k₁ k₂ : ℝ), 0 < k₁ → k₁ ≤ k₂ → ∀ (t : ℝ), 0 < t → ∀ x,
      w k₂ t x ≤ w k₁ t x) := by
  have hSliceCont (k : ℝ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) :
      Continuous (w k t) := by
    rcases hw k hk with ⟨_, _, _, _, _, _, hcont⟩
    have hmap : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro x _
      exact ⟨ht, Set.mem_univ _⟩
    have hcontOn := hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    exact continuousOn_univ.mp hcontOn
  constructor
  · intro k hk t ht x
    have hslice := hSliceCont k hk t ht
    have hLower := tSelectionOrderedLimitsContinuousNonnegativeOfGibbsAE U ε hUlip
      (w k t) hslice (hLowerAE k hk t ht) x
    have hUpperDiffAE : 0 ≤ᵐ[GKEK.gibbs U ε] (fun y => 1 - w k t y) := by
      filter_upwards [hUpperAE k hk t ht] with y hy
      exact sub_nonneg.mpr hy
    have hUpperDiff := tSelectionOrderedLimitsContinuousNonnegativeOfGibbsAE
      U ε hUlip
      (fun y => 1 - w k t y) (continuous_const.sub hslice) hUpperDiffAE x
    exact ⟨hLower, by linarith⟩
  · intro k₁ k₂ hk₁ hk₁₂ t ht x
    have hslice₁ := hSliceCont k₁ hk₁ t ht
    have hslice₂ := hSliceCont k₂ (lt_of_lt_of_le hk₁ hk₁₂) t ht
    have hDiffAE : 0 ≤ᵐ[GKEK.gibbs U ε] (fun y => w k₁ t y - w k₂ t y) := by
      filter_upwards [hOrderAE k₁ k₂ hk₁ hk₁₂ t ht] with y hy
      exact sub_nonneg.mpr hy
    have hDiff := tSelectionOrderedLimitsContinuousNonnegativeOfGibbsAE U ε hUlip
      (fun y => w k₁ t y - w k₂ t y) (hslice₁.sub hslice₂) hDiffAE x
    exact sub_nonneg.mp hDiff

/-- The three integral-limit clauses of the ordered limits step in the proof of equation
(eq:ek-t-selection): once the pointwise range and penalty ordering are known, the fixed-time infimum
and the outer monotone limit follow from interval-integral order and complete-lattice convergence.
-/
private theorem tSelectionOrderedLimitsIntegralClauses {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (B : Set (GKEK.Phase d))
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ (k : ℝ), 0 < k → GKEK.IsPenalizedSolution U γ ε B k (w k))
    (hRange : ∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t → ∀ x,
      0 ≤ w k t x ∧ w k t x ≤ 1)
    (hOrder : ∀ (k₁ k₂ : ℝ), 0 < k₁ → k₁ ≤ k₂ → ∀ (t : ℝ), 0 < t → ∀ x,
      w k₂ t x ≤ w k₁ t x) :
    (∀ t : ℝ≥0, ∀ x,
      let inner := ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)
      0 ≤ inner ∧ inner ≤ ENNReal.ofReal t ∧
        Filter.Tendsto (fun k : {k : ℝ // 0 < k} =>
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)) atTop (nhds inner)) ∧
    (∀ x, Monotone (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x))) ∧
    ∀ x, Filter.Tendsto (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)) atTop
      (nhds (GKEK.Raw.hitTime w x)) := by
  have hMonoIntegral (x : GKEK.Phase d) :
      Monotone (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)) := by
    intro t₁ t₂ ht
    change (⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t₁ : ℝ), w k.1 s x)) ≤
      ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t₂ : ℝ), w k.1 s x)
    apply le_iInf
    intro (k : {k : ℝ // 0 < k})
    calc
      (⨅ j : {k : ℝ // 0 < k}, ENNReal.ofReal
          (∫ s in (0 : ℝ)..(t₁ : ℝ), w j.1 s x)) ≤
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t₁ : ℝ), w k.1 s x) := iInf_le _ _
      _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..(t₂ : ℝ), w k.1 s x) :=
        ENNReal.ofReal_le_ofReal
          (tSelectionOrderedLimitsIntegralOrder U γ ε B w hw hRange
            k.1 k.2 t₁ t₂ ht x)
  refine ⟨?_, hMonoIntegral, ?_⟩
  · intro t x
    let F : {k : ℝ // 0 < k} → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)
    have hFanti : Antitone F := by
      intro k₁ k₂ hk
      apply ENNReal.ofReal_le_ofReal
      apply intervalIntegral.integral_mono_on_of_le_Ioo t.2
        (tSelectionOrderedLimitsIntervalIntegrable U γ ε B w hw k₂.1 k₂.2 t x)
        (tSelectionOrderedLimitsIntervalIntegrable U γ ε B w hw k₁.1 k₁.2 t x)
      intro s hs
      exact hOrder k₁.1 k₂.1 k₁.2 hk s hs.1 x
    have hIntBounded :
        0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), w (⟨1, by norm_num⟩ : {k : ℝ // 0 < k}).1 s x ∧
        (∫ s in (0 : ℝ)..(t : ℝ), w (⟨1, by norm_num⟩ : {k : ℝ // 0 < k}).1 s x) ≤ (t : ℝ) := by
      constructor
      · apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
        exact tSelectionOrderedLimitsTimeAEPos w 1 t
          (fun s hs y => (hRange 1 (by norm_num) s hs y).1) x
      · have hInt := tSelectionOrderedLimitsIntervalIntegrable U γ ε B w hw 1
          (by norm_num) t x
        have hmono := intervalIntegral.integral_mono_on_of_le_Ioo t.2 hInt intervalIntegrable_const
          (fun s hs => (hRange 1 (by norm_num) s hs.1 x).2)
        have hconst : (∫ s in (0 : ℝ)..(t : ℝ), (1 : ℝ)) = (t : ℝ) := by simp
        exact hmono.trans_eq hconst
    refine ⟨bot_le, ?_, ?_⟩
    · calc
        (⨅ k, F k) ≤ F ⟨1, by norm_num⟩ := iInf_le _ _
        _ ≤ ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_le_ofReal hIntBounded.2
    · simpa [F] using (tendsto_atTop_iInf hFanti)
  · intro x
    simpa [GKEK.Raw.hitTime] using (tendsto_atTop_iSup (hMonoIntegral x))

/-- Conditional assembly helper for the ordered limits step in the proof of equation
(eq:ek-t-selection): the complete target follows from its three fixed-time Gibbs-a.e. comparison
clauses. The target export itself must still derive those clauses from the frozen weak solution
data. -/
private theorem tSelectionOrderedLimitsOfGibbsAEComparisons {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ)
    (B : Set (GKEK.Phase d))
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ (k : ℝ), 0 < k → GKEK.IsPenalizedSolution U γ ε B k (w k))
    (hLowerAE : ∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t →
      0 ≤ᵐ[GKEK.gibbs U ε] (w k t))
    (hUpperAE : ∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t →
      (w k t) ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1))
    (hOrderAE : ∀ (k₁ k₂ : ℝ), 0 < k₁ → k₁ ≤ k₂ → ∀ (t : ℝ), 0 < t →
      (w k₂ t) ≤ᵐ[GKEK.gibbs U ε] (w k₁ t)) :
    (∀ (k : ℝ), 0 < k → ∀ (t : ℝ), 0 < t → ∀ x,
      0 ≤ w k t x ∧ w k t x ≤ 1) ∧
    (∀ (k₁ k₂ : ℝ), 0 < k₁ → k₁ ≤ k₂ → ∀ (t : ℝ), 0 < t → ∀ x,
      w k₂ t x ≤ w k₁ t x) ∧
    (∀ t : ℝ≥0, ∀ x,
      let inner := ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)
      0 ≤ inner ∧ inner ≤ ENNReal.ofReal t ∧
        Filter.Tendsto (fun k : {k : ℝ // 0 < k} =>
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)) atTop (nhds inner)) ∧
    (∀ x, Monotone (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x))) ∧
    ∀ x, Filter.Tendsto (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)) atTop
      (nhds (GKEK.Raw.hitTime w x)) := by
  have hPoint := tSelectionOrderedLimitsPointwiseClausesOfGibbsAE U γ ε hU.lip
    B w hw hLowerAE hUpperAE hOrderAE
  have hIntegral := tSelectionOrderedLimitsIntegralClauses U γ ε B w hw
    hPoint.1 hPoint.2
  exact ⟨hPoint.1, hPoint.2, hIntegral.1, hIntegral.2.1, hIntegral.2.2⟩

local instance instAssemblyTSelectionOrderedLimitsGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem tSelectionOrderedLimitsVolumeRestrictCompactLE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKT : K ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∃ a : ℝ, 0 < a ∧ volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ •
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  classical
  by_cases hKne : K.Nonempty
  · let P : Set (GKEK.Phase d) := Prod.snd '' K
    have hP : IsCompact P := hK.image continuous_snd
    have hPne : P.Nonempty := hKne.image _
    obtain ⟨x₀, hx₀, hmin⟩ := hP.exists_isMinOn hPne
      ((Real.continuous_exp.comp
        ((hUlip.continuous.comp (WithLp.continuous_fst 2 _ _)).add
          ((continuous_norm.comp (WithLp.continuous_snd 2 _ _)).pow 2 |>.div_const 2)
          |>.neg.div_const ε)).continuousOn)
    have hρ₀ : 0 < GKEK.gibbsDensity U ε x₀ := by
      simp [GKEK.gibbsDensity, Real.exp_pos]
    let a : ℝ := GKEK.gibbsDensity U ε x₀ / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hρ : ∀ x ∈ P, a ≤ GKEK.gibbsDensity U ε x := by
      intro x hx
      have hminx := hmin hx
      change GKEK.gibbsDensity U ε x₀ ≤ GKEK.gibbsDensity U ε x at hminx
      dsimp [a]
      linarith
    have hPdom : volume.restrict P ≤ (ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε := by
      have hPmeas : MeasurableSet P := hP.isClosed.measurableSet
      have ha0 : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha
      have hratio : P.indicator (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume]
          fun x => (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        filter_upwards with x
        by_cases hx : x ∈ P
        · have hle : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
            ENNReal.ofReal_le_ofReal (hρ x hx)
          have hdiv : 1 ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) / ENNReal.ofReal a :=
            (ENNReal.le_div_iff_mul_le (Or.inl ha0)
              (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa using hle)
          simpa [ENNReal.div_eq_inv_mul, Set.indicator_of_mem hx] using hdiv
        · simp [Set.indicator_of_notMem hx]
      calc
        volume.restrict P = volume.withDensity (P.indicator (fun _ => (1 : ℝ≥0∞))) := by
          symm
          exact withDensity_indicator_one hPmeas
        _ ≤ volume.withDensity (fun x =>
            (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
          withDensity_mono hratio
        _ = (ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε := by
          rw [show (fun x => (ENNReal.ofReal a)⁻¹ *
              ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =
              (ENNReal.ofReal a)⁻¹ • (fun x =>
                ENNReal.ofReal (GKEK.gibbsDensity U ε x)) by
            funext x
            simp [smul_eq_mul]]
          rw [withDensity_smul' (ENNReal.ofReal a)⁻¹
            (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))
            (ENNReal.inv_ne_top.mpr ha0)]
          rfl
    have hrect : K ⊆ Ioo 0 T ×ˢ P := by
      rintro z hz
      exact ⟨(hKT hz).1, ⟨z, hz, rfl⟩⟩
    have hprod : volume.restrict (Ioo 0 T ×ˢ P) =
        (volume.restrict (Ioo 0 T)).prod (volume.restrict P) := by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (GKEK.Phase d))) (Ioo 0 T) P
      simpa only [← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h.symm
    refine ⟨a, ha, ?_⟩
    calc
      volume.restrict K ≤ volume.restrict (Ioo 0 T ×ˢ P) :=
        Measure.restrict_mono_set volume hrect
      _ = (volume.restrict (Ioo 0 T)).prod (volume.restrict P) := hprod
      _ ≤ (volume.restrict (Ioo 0 T)).prod ((ENNReal.ofReal a)⁻¹ •
            GKEK.gibbs U ε) := Measure.prod_mono le_rfl hPdom
      _ = (ENNReal.ofReal a)⁻¹ •
            ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        Measure.prod_smul_right _
  · refine ⟨1, by norm_num, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hKne, Measure.restrict_empty]
    exact bot_le

private theorem tSelectionOrderedLimitsGradientMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (_hT : 0 < T) (hGmeas : Measurable G)
    (hGenergy : ∫⁻ t in Icc 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ 2
      ∂GKEK.gibbs U ε < (∞ : ℝ≥0∞)) :
    MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hGae : AEStronglyMeasurable G μ := hGmeas.aestronglyMeasurable
  have hIcc : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂
      ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) < ⊤ := by
    have hTonelli := MeasureTheory.lintegral_prod
      (μ := volume.restrict (Icc 0 T)) (ν := GKEK.gibbs U ε)
      (fun z : ℝ × GKEK.Phase d => ‖G z‖ₑ ^ (2 : ℕ))
      ((hGmeas.aemeasurable (μ :=
        (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε))).eNorm.pow_const 2)
    calc
      _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂
          ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) := by
            apply lintegral_congr
            intro z
            simp
      _ = _ := hTonelli
      _ < ⊤ := by simpa using hGenergy
  have hμle : μ ≤ (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε) := by
    dsimp [μ]
    exact Measure.prod_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) le_rfl
  have hIoo : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ μ < ⊤ := by
    calc
      _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂ μ := by
        apply lintegral_congr
        intro z
        simp
      _ ≤ ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂
          ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) :=
        lintegral_mono' hμle le_rfl
      _ < ⊤ := by
        calc
          _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂
              ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) := by
                apply lintegral_congr
                intro z
                simp
          _ < ⊤ := hIcc
  rw [memLp_iff]
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hGae).2 hIoo

private theorem tSelectionOrderedLimitsTsupportOfZeroOff {α β : Type*}
    [TopologicalSpace α] [T2Space α] [Zero β] {f : α → ℝ} {g : α → β}
    (hzero : ∀ x, x ∉ tsupport f → g x = 0) : tsupport g ⊆ tsupport f := by
  change closure (Function.support g) ⊆ tsupport f
  apply closure_minimal
  · intro x hx
    by_contra hxf
    have hg0 := hzero x hxf
    have hne : g x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hg0
  · exact isClosed_tsupport (f := f)

private theorem tSelectionOrderedLimitsGradPComponent {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i = _
  have hcoord : fderiv ℝ (fun p : GKEK.Pos d =>
      φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1) =
      gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i := by
    calc
      _ = inner ℝ (gradient (fun p : GKEK.Pos d =>
          φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i (1 : ℝ)) :=
        (inner_gradient_left (f := fun p : GKEK.Pos d =>
          φ (z.1, GKEK.Phase.mk z.2.q p)) (x := z.2.p)
          (y := EuclideanSpace.single i (1 : ℝ))).symm
      _ = _ := by rw [EuclideanSpace.inner_single_right]; simp
  exact hcoord.symm

private theorem tSelectionOrderedLimitsGradPZeroOff {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  have hlocal : φ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective
    rfl
  have hp : (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun _ => 0) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) (𝓝 z.2.p) (𝓝 z) := by
      simpa [hphase] using hc.tendsto
    exact hlocal.comp_tendsto hm
  have hderiv := hp.gradient_eq
  unfold GKEK.gradP
  change gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
  rw [hderiv]
  simp

private theorem tSelectionOrderedLimitsGradPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    exact (WithLp.contDiff_ofLp.comp contDiff_snd).snd
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) :=
    (hq.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have htime : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := htime.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hp contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact (tSelectionOrderedLimitsGradPComponent φ z i).symm
  rw [← hcoord]
  exact hpartial i

set_option linter.style.haveILetI false in
private theorem tSelectionOrderedLimitsLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instAssemblyTSelectionLocallyFiniteCompactVolume :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem tSelectionOrderedLimitsDifferentialCongr {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hfg : f =ᶠ[𝓝 z] g) :
    GKEK.dT f z = GKEK.dT g z ∧ GKEK.gradQ f z = GKEK.gradQ g z ∧
      GKEK.gradP f z = GKEK.gradP g z ∧ GKEK.lapP f z = GKEK.lapP g z := by
  have ht : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1] (fun t => g (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    exact hfg.comp_tendsto (by simpa using hc.tendsto)
  have hq : (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => g (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hself : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    have hm : Tendsto (fun q : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk q z.2.p)) (𝓝 z.2.q) (𝓝 z) := by
      simpa [hself] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hself : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    have hm : Tendsto (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) (𝓝 z.2.p) (𝓝 z) := by
      simpa [hself] using hc.tendsto
    exact hfg.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => f (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem tSelectionOrderedLimitsCutTestAtT {d : ℕ}
    (T : ℝ) (hT : 0 < T) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsTest ψ)
    (hdisj : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T / 2 ∧ ∃ ψc : ℝ × GKEK.Phase d → ℝ,
      GKEK.IsTest ψc ∧ (∀ z, z.1 < T → ψc z = ψ z) ∧
        (∀ z, T ≤ z.1 → ψc z = 0) ∧
        (∀ z, T - δ < z.1 → z.1 < T → ψc z = 0) ∧
        (∀ x, ψc (0, x) = ψ (0, x)) := by
  classical
  let times : Set ℝ := Prod.fst '' tsupport ψ
  have htimes : IsCompact times := hψ.2.image continuous_fst
  have hTnot : T ∉ times := by
    rintro ⟨z, hz, rfl⟩
    exact (Set.disjoint_left.mp hdisj hz) ⟨rfl, Set.mem_univ _⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp htimes.isClosed.isOpen_compl T hTnot
  let δ : ℝ := min (r / 2) (T / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < r := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδT : δ ≤ T / 2 := by
    dsimp [δ]
    exact min_le_right _ _
  have hψzero (z : ℝ × GKEK.Phase d) (hz : |z.1 - T| < r) : ψ z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzsupport
    have htime : z.1 ∈ times := ⟨z, hzsupport, rfl⟩
    apply (hball ?_ htime)
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hz
  let χ : ℝ → ℝ := fun t =>
    1 - Real.smoothTransition ((t - (T - δ)) / (2 * δ))
  have hχ : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (2 * δ)))
  have hχleft (t : ℝ) (ht : t ≤ T - δ) : χ t = 1 := by
    have harg : (t - (T - δ)) / (2 * δ) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · positivity
    simp [χ, Real.smoothTransition.zero_of_nonpos harg]
  have hχright (t : ℝ) (ht : T + δ ≤ t) : χ t = 0 := by
    have harg : 1 ≤ (t - (T - δ)) / (2 * δ) := by
      apply (one_le_div (by positivity)).2
      linarith
    simp [χ, Real.smoothTransition.one_of_one_le harg]
  let ψc : ℝ × GKEK.Phase d → ℝ := fun z => χ z.1 * ψ z
  have hψcSmooth : ContDiff ℝ ∞ ψc := by
    dsimp [ψc]
    exact (hχ.comp contDiff_fst).mul hψ.1
  have hψcSupport : tsupport ψc ⊆ tsupport ψ :=
    tSelectionOrderedLimitsTsupportOfZeroOff (fun z hz => by
      have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [ψc, hψz])
  have hψcCompact : HasCompactSupport ψc :=
    hψ.2.of_isClosed_subset (isClosed_tsupport (f := ψc)) hψcSupport
  have hEqBelow (z : ℝ × GKEK.Phase d) (ht : z.1 < T) : ψc z = ψ z := by
    by_cases hcut : z.1 ≤ T - δ
    · change χ z.1 * ψ z = ψ z
      rw [hχleft z.1 hcut]
      simp
    · have hgap : |z.1 - T| < δ := by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.le)]
        dsimp [δ] at hδ
        have : T - δ < z.1 := lt_of_not_ge hcut
        linarith
      have hz0 : ψ z = 0 := hψzero z (lt_of_lt_of_le hgap (le_of_lt hδr))
      simp [ψc, hz0]
  have hEqAbove (z : ℝ × GKEK.Phase d) (ht : T ≤ z.1) : ψc z = 0 := by
    by_cases hcut : T + δ ≤ z.1
    · change χ z.1 * ψ z = 0
      rw [hχright z.1 hcut]
      simp
    · have hgap : |z.1 - T| < δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht)]
        have : z.1 < T + δ := lt_of_not_ge hcut
        linarith
      have hz0 : ψ z = 0 := hψzero z (lt_of_lt_of_le hgap (le_of_lt hδr))
      simp [ψc, hz0]
  have hEqZero (x : GKEK.Phase d) : ψc (0, x) = ψ (0, x) := by
    apply hEqBelow
    linarith
  have hEqBand (z : ℝ × GKEK.Phase d) (hlo : T - δ < z.1)
      (hhi : z.1 < T) : ψc z = 0 := by
    have hgap : |z.1 - T| < δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hhi.le)]
      linarith
    have hz0 : ψ z = 0 := hψzero z (lt_of_lt_of_le hgap (le_of_lt hδr))
    simp [ψc, hz0]
  exact ⟨δ, hδ, hδT, ψc, ⟨hψcSmooth, hψcCompact⟩, hEqBelow,
    hEqAbove, hEqBand, hEqZero⟩

private theorem tSelectionOrderedLimitsMomentumPartialEqLineDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e =
    lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem tSelectionOrderedLimitsConstantWeakGradient {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D (fun _ => a) (fun _ => 0) := by
  refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKD
    haveI instTSelectionOrderedLimitsConstantFunctionFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const a
  · intro K hK hKD
    haveI instTSelectionOrderedLimitsConstantGradientFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const 0
  · intro ψ hψ hψD i
    let v : ℝ × GKEK.Phase d :=
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    let φ : 𝓓(⟨D, hD⟩, ℝ) := ⟨ψ, hψ.1, hψ.2, hψD⟩
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
        (fun _ : ℝ × GKEK.Phase d => a) (fun _ => (0 : ℝ)) v :=
      TauCeti.hasWeakLineDerivOn_const a
    have hid := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hleft := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => a) φ v
    have hright := TauCeti.setIntegral_smul_eq_integral_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) φ
    have hidSet := hid
    rw [← hleft, ← hright] at hidSet
    have hid' : ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume =
        -∫ z in D, ψ z * (0 : ℝ) ∂volume := by
      change (∫ z in D, lineDeriv ℝ ψ z v * a ∂volume) =
        -(∫ z in D, ψ z * (0 : ℝ) ∂volume) at hidSet
      exact hidSet
    have hpartial : ∀ z, GKEK.spacetimeMomentumPartial ψ i z = lineDeriv ℝ ψ z v := by
      intro z
      simpa only [v] using tSelectionOrderedLimitsMomentumPartialEqLineDeriv ψ hψ.1 i z
    calc
      ∫ z in D, (fun _ : ℝ × GKEK.Phase d => a) z *
          GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            change a * GKEK.spacetimeMomentumPartial ψ i z = _
            rw [hpartial z]
            ring
      _ = -∫ z in D, ψ z * (0 : ℝ) ∂volume := hid'
      _ = -∫ z in D, (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) z i * ψ z ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        simp

private theorem tSelectionOrderedLimitsTimePartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hψ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem tSelectionOrderedLimitsTimePartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.dT ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
  have hdiff := tSelectionOrderedLimitsDifferentialCongr ψ (fun _ => (0 : ℝ)) z hlocal
  simpa [GKEK.dT] using hdiff.1

set_option linter.style.haveILetI false in
private theorem tSelectionOrderedLimitsTimeDerivativeProductZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) (hT : 0 < T)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∫ t in Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε ∂volume = 0 := by
  let μ := GKEK.gibbs U ε
  let ν := (volume.restrict (Ioo 0 T)).prod μ
  let f : ℝ × GKEK.Phase d → ℝ := GKEK.dT ψ
  haveI instTSelectionOrderedLimitsTimeGibbsFinite : IsFiniteMeasure μ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hUlip hConf
  haveI instTSelectionOrderedLimitsTimeStripFinite : IsFiniteMeasure ν := by
    dsimp [ν, μ]
    exact GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  haveI instTSelectionOrderedLimitsTimeProductLocallyFinite : IsLocallyFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hsupport : tsupport f ⊆ tsupport ψ := by
    change closure (Function.support f) ⊆ tsupport ψ
    apply closure_minimal
    · intro z hz
      by_contra hzψ
      exact hz (tSelectionOrderedLimitsTimePartialZeroOutside ψ z hzψ)
    · exact isClosed_tsupport ψ
  have hcompact : HasCompactSupport f := by
    change IsCompact (tsupport f)
    exact hψ.2.of_isClosed_subset (isClosed_tsupport (f := f)) hsupport
  have hcont : Continuous f := (tSelectionOrderedLimitsTimePartialContDiff ψ hψ.1).continuous
  have hfint : Integrable f ν := hcont.integrable_of_hasCompactSupport hcompact
  have htime (x : GKEK.Phase d) :
      ∫ t in Ioo 0 T, f (t, x) ∂volume = 0 := by
    let line : ℝ → ℝ := fun t => ψ (t, x)
    have hlineCont : ContDiff ℝ ∞ line := hψ.1.comp (contDiff_id.prodMk contDiff_const)
    have hlineDerivInt : IntervalIntegrable (deriv line) volume 0 T :=
      hlineCont.continuous_deriv (by norm_num) |>.intervalIntegrable 0 T
    have hend (s : ℝ) (hs : s = 0 ∨ s = T) : line s = 0 := by
      by_contra hne
      have hz : (s, x) ∈ Function.support ψ := Function.mem_support.mpr hne
      have hstrip := hψD (subset_tsupport ψ hz)
      rcases hs with rfl | rfl
      · exact (not_lt_of_ge le_rfl) hstrip.1.1
      · exact (not_lt_of_ge le_rfl) hstrip.1.2
    calc
      ∫ t in Ioo 0 T, f (t, x) ∂volume =
          ∫ t in Ioc 0 T, f (t, x) ∂volume := integral_Ioc_eq_integral_Ioo.symm
      _ = ∫ t in 0..T, f (t, x) ∂volume :=
        (intervalIntegral.integral_of_le hT.le).symm
      _ = line T - line 0 := by
        calc
          _ = ∫ t in 0..T, deriv line t ∂volume := by
            apply intervalIntegral.integral_congr
            intro t ht
            rfl
          _ = line T - line 0 :=
            intervalIntegral.integral_deriv_eq_sub
              (fun t ht => hlineCont.differentiable (by norm_num) t) hlineDerivInt
      _ = 0 := by rw [hend T (Or.inr rfl), hend 0 (Or.inl rfl), sub_self]
  calc
    ∫ t in Ioo 0 T, ∫ x, f (t, x) ∂μ ∂volume = ∫ z, f z ∂ν :=
      (integral_prod f hfint).symm
    _ = ∫ x, ∫ t in Ioo 0 T, f (t, x) ∂volume ∂μ := integral_prod_symm f hfint
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with x
      exact htime x

private theorem tSelectionOrderedLimitsAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ)
    (_hψ : ContDiff ℝ ∞ ψ) (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.adjOp U γ ε ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
  have hdiff := tSelectionOrderedLimitsDifferentialCongr ψ (fun _ => (0 : ℝ)) z hlocal
  rw [GKEK.adjOp, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem tSelectionOrderedLimitsPhaseSliceTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  refine ⟨hψ.1.comp (by fun_prop), ?_⟩
  change IsCompact (tsupport (fun x : GKEK.Phase d => ψ (t, x)))
  have hK : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
  let slice : GKEK.Phase d → ℝ × GKEK.Phase d := fun x => (t, x)
  have hsupport : tsupport (fun x : GKEK.Phase d => ψ (t, x)) ⊆
      Prod.snd '' tsupport ψ := by
    intro x hx
    have hpull : x ∈ slice ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hK.of_isClosed_subset
    (isClosed_tsupport (f := fun x : GKEK.Phase d => ψ (t, x))) hsupport

private theorem tSelectionOrderedLimitsTimePartialTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest (GKEK.dT ψ) := by
  refine ⟨tSelectionOrderedLimitsTimePartialContDiff ψ hψ.1, ?_⟩
  change IsCompact (tsupport (GKEK.dT ψ))
  apply hψ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.dT ψ))
  change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    exact hz (tSelectionOrderedLimitsTimePartialZeroOutside ψ z hnot)
  · exact isClosed_tsupport ψ

private theorem tSelectionOrderedLimitsCompactNormBound {α : Type*}
    [TopologicalSpace α] [T2Space α] {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : α → β) (hf : Continuous f) (hK : IsCompact (tsupport f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  let K : Set α := tsupport f
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
    have hdist : dist (f x) 0 ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
    simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)
  · have hzero : f x = 0 := by
      by_contra hne
      have hxSupport : x ∈ Function.support f := Function.mem_support.mpr hne
      exact hx (by simpa [K] using subset_tsupport f hxSupport)
    simp [hzero, le_max_right R 0]

set_option linter.style.haveILetI false in
private theorem tSelectionOrderedLimitsZeroCauchySolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (_hUlip : LocallyLipschitz U)
    (_hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (γ ε T : ℝ) (_hε : 0 < ε) (hT : 0 < T)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) (k : ℝ) (hk : 0 < k) :
    GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 0) (fun _ => 0) (fun x => k * B.indicator (fun _ => (1 : ℝ)) x)
      (fun _ _ => 0) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
  letI instTSelectionOrderedLimitsZeroGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε _hε _hUlip _hConf
  letI instTSelectionOrderedLimitsZeroStripFinite :
      IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T _hε _hUlip _hConf
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) (fun _ => 0) κ := by
    refine ⟨MemLp.zero, MemLp.zero, ?_, ?_⟩
    · change MemLp κ ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      have hκMeas : Measurable κ := measurable_const.mul
        (Measurable.indicator measurable_const hB)
      have hbound : ∀ x, |κ x| ≤ k := by
        intro x
        by_cases hx : x ∈ B
        · simp [κ, hx, abs_of_pos hk]
        · simp [κ, hx, hk.le]
      apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hbound x
    · filter_upwards [] with x
      by_cases hx : x ∈ B
      · simp [κ, hx, hk.le]
      · simp [κ, hx]
  have hGraph : GKEK.KineticCauchyGraphSpace U ε T (fun _ _ => (0 : ℝ)) := by
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · exact MemLp.zero
    · exact MemLp.zero
    · refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
      · intro K hK hKD
        letI instTSelectionOrderedLimitsZeroFunctionFinite : IsFiniteMeasure (volume.restrict K) :=
          ⟨by simpa using hK.measure_lt_top⟩
        exact MemLp.zero
      · intro K hK hKD
        letI instTSelectionOrderedLimitsZeroGradientFinite : IsFiniteMeasure (volume.restrict K) :=
          ⟨by simpa using hK.measure_lt_top⟩
        exact MemLp.zero
      · intro φ hφ hφD i
        simp [Function.uncurry]
  have hL2 : GKEK.KineticL2ContinuousOnStrip U ε T (fun _ _ => (0 : ℝ)) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact MemLp.zero
    · intro t ht
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
        (𝓝[Icc 0 T] t) (𝓝 0))
  have hBound : GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry (fun _ _ => (0 : ℝ))) := by
    change MemLp (Function.uncurry (fun _ _ => (0 : ℝ))) ⊤
      (volume.restrict (Icc 0 T ×ˢ Set.univ))
    exact MemLp.zero
  refine ⟨⟨hT, hdata⟩, hBound, ?_, hGraph, ?_, ?_, ?_⟩
  · filter_upwards [] with x
    rfl
  · intro t ht
    exact MemLp.zero
  · intro t ht
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
      (𝓝[Icc 0 T] t) (𝓝 0))
  · intro ψ hψ
    simp

private theorem tSelectionOrderedLimitsZeroWellsSolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) (k : ℝ) (hk : 0 < k) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
      (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) (fun _ _ => (0 : ℝ)) := by
  classical
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  have hκMeas : Measurable κ := measurable_const.mul
    (Measurable.indicator measurable_const hB)
  have hκBound : ∀ x, |κ x| ≤ k := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx, abs_of_pos hk, hk.le]
  change GKEK.MeasurableOnDomain Set.univ f ∧
    GKEK.MeasurableOnDomain Set.univ κ ∧
    GKEK.MeasurableOnDomain (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
    GKEK.EssentiallyBoundedOn volume Set.univ f ∧
    GKEK.EssentiallyBoundedOn volume Set.univ κ ∧
    GKEK.EssentiallyBoundedOn volume (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
    (∀ᵐ x ∂volume, 0 ≤ κ x) ∧
    ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T f g κ (fun _ _ => 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun x : {x // x ∈ Set.univ} => f x.1)
    exact measurable_const
  · change Measurable (fun x : {x // x ∈ Set.univ} => κ x.1)
    exact hκMeas.comp measurable_subtype_coe
  · change Measurable (fun z : {z // z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g z.1)
    exact measurable_const
  · exact memLp_top_const 0
  · change MemLp κ ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact hκBound x
  · exact MemLp.zero
  · filter_upwards [] with x
    by_cases hx : x ∈ B <;> simp [κ, hx, hk.le]
  · intro T hT
    simpa [f, g, κ] using tSelectionOrderedLimitsZeroCauchySolution
      U hUlip hConf γ ε T hε hT B hB k hk

set_option linter.style.haveILetI false in
private theorem tSelectionOrderedLimitsConstantOneSupersolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k) (hT : 0 < T)
    (hUlip : LocallyLipschitz U) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) :
    GKEK.IsKineticCauchySupersolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => k * B.indicator (fun _ => (1 : ℝ)) x) (fun _ _ => 1) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => (1 : ℝ)) x
  let one : ℝ → GKEK.Phase d → ℝ := fun _ _ => 1
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let μ := GKEK.gibbs U ε
  let ν := (volume.restrict (Ioo 0 T)).prod μ
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
  haveI instTSelectionOrderedLimitsOneGibbsFinite : IsFiniteMeasure μ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite U ε hε hUlip hConf
  haveI instTSelectionOrderedLimitsOneStripFinite : IsFiniteMeasure ν := by
    dsimp [ν, μ]
    exact GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  have hκMeas : Measurable κ := measurable_const.mul
    (Measurable.indicator measurable_const hB)
  have hκBound : ∀ x, |κ x| ≤ k := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx, abs_of_pos hk, hk.le]
  have hκNonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B <;> simp [κ, hx, hk.le]
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => (1 : ℝ))
      (fun _ : ℝ × GKEK.Phase d => 0) κ := by
    refine ⟨?_, MemLp.zero, ?_, ?_⟩
    · exact memLp_top_const 1
    · change MemLp κ ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hκBound x
    · filter_upwards [] with x
      exact hκNonneg x
  have hBound : GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry one) := by
    change MemLp (Function.uncurry one) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact memLp_top_const 1
  have hWeakGradient := tSelectionOrderedLimitsConstantWeakGradient D hD 1
  have hGraph : GKEK.KineticCauchyGraphSpace U ε T one := by
    refine ⟨fun _ => 0, ?_, ?_, hWeakGradient⟩
    · change MemLp (Function.uncurry one) 2 ν
      exact memLp_const 1
    · exact MemLp.zero
  have hL2 : GKEK.KineticL2ContinuousOnStrip U ε T one := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact memLp_const 1
    · intro t ht
      have hzero : (fun r : ℝ => ∫ x, (one r x - one t x) ^ 2 ∂μ) = fun _ => 0 := by
        funext r
        simp [one]
      rw [hzero]
      exact tendsto_const_nhds
  have hadmissible : GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun _ => 1) (fun _ => 0) κ one := by
    refine ⟨hT, hdata, hBound, hGraph, hL2, ?_⟩
    filter_upwards [] with x
    rfl
  refine ⟨hadmissible, ?_⟩
  intro ψ hψ hψD hψNonneg
  have hψBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |ψ z| ≤ C := by
    obtain ⟨C, hC, hbound⟩ :=
      tSelectionOrderedLimitsCompactNormBound ψ hψ.1.continuous hψ.2
    refine ⟨C, hC, ?_⟩
    intro z
    simpa [Real.norm_eq_abs] using hbound z
  obtain ⟨C, hC, hψBound⟩ := hψBound
  let source : ℝ × GKEK.Phase d → ℝ := fun z => κ z.2 * ψ z
  have hsourceMeas : Measurable source :=
    (hκMeas.comp measurable_snd).mul hψ.1.continuous.measurable
  have hsourceInt : Integrable source ν := by
    apply Integrable.of_bound hsourceMeas.aestronglyMeasurable (k * C)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hκBound z.2) (hψBound z) (abs_nonneg _) hk.le
  have hDtest := tSelectionOrderedLimitsTimePartialTest ψ hψ
  have hDproductInt : Integrable (GKEK.dT ψ) ν := by
    have hcompact : HasCompactSupport (GKEK.dT ψ) := hDtest.2
    exact hDtest.1.continuous.integrable_of_hasCompactSupport hcompact
  have hDtimeInt : Integrable
      (fun t => ∫ x, GKEK.dT ψ (t, x) ∂μ) (volume.restrict (Ioo 0 T)) :=
    hDproductInt.integral_prod_left
  have hsourceTimeInt : Integrable
      (fun t => ∫ x, source (t, x) ∂μ) (volume.restrict (Ioo 0 T)) :=
    hsourceInt.integral_prod_left
  have htimeZero := tSelectionOrderedLimitsTimeDerivativeProductZero
    U ε T hε hUlip hConf hT ψ hψ hψD
  have hOpZero (t : ℝ) :
      ∫ x, GKEK.adjOp U γ ε ψ (t, x) ∂μ = 0 := by
    let χ : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    have hχ := tSelectionOrderedLimitsPhaseSliceTest ψ hψ t
    have hIBP := GKEK.Internal.Cauchy.lionsWeightedIntegrationByParts
      U γ ε hγ hε hUlip (fun _ => (1 : ℝ)) χ contDiff_const
      hχ
    convert hIBP.2 using 1
    apply integral_congr_ae
    filter_upwards [] with x
    rfl
  have hOpInt (t : ℝ) : Integrable (fun x => GKEK.adjOp U γ ε ψ (t, x)) μ := by
    let χ : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    let Lχ : GKEK.Phase d → ℝ := fun x =>
      GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => χ z.2) (0, x)
    have hχ := tSelectionOrderedLimitsPhaseSliceTest ψ hψ t
    have hLsupport : Function.support Lχ ⊆ tsupport χ := by
      intro x hx
      by_contra hxχ
      have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hxχ
      have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)]
          fun _ => (0 : ℝ) :=
        hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
      have hdiff := tSelectionOrderedLimitsDifferentialCongr
        (fun z : ℝ × GKEK.Phase d => χ z.2) (fun _ => (0 : ℝ)) (0, x) hlocal
      have hzero : Lχ x = 0 := by
        dsimp [Lχ, GKEK.gibbsAdjointTestOperator]
        rw [GKEK.adjOp, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2]
        simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
      exact (Function.mem_support.mp hx) hzero
    have hOpBounds := GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
      U γ ε hγ hε hUlip (tsupport χ) hχ.2
    obtain ⟨_, _hCOp, hbound⟩ := hOpBounds.2
    have hLInt := (hbound .forward χ (hχ.1.of_le (by norm_num))).2.2
      (fun _ => (1 : ℝ)) continuous_const (Or.inr hLsupport)
    have hLInt' : Integrable Lχ μ := by
      simpa [Lχ, GKEK.gibbsAdjointTestOperator] using hLInt
    have heq : Lχ = fun x => GKEK.adjOp U γ ε ψ (t, x) := by
      funext x
      rfl
    rw [heq] at hLInt'
    exact hLInt'
  have hsourceNonneg (t : ℝ) : 0 ≤ ∫ x, source (t, x) ∂μ := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (hκNonneg x) (hψNonneg (t, x))
  have hphase (t : ℝ) :
      ∫ x, one t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + source (t, x)) ∂μ =
        -(∫ x, GKEK.dT ψ (t, x) ∂μ) + ∫ x, source (t, x) ∂μ := by
    have hdtTest := tSelectionOrderedLimitsTimePartialTest ψ hψ
    have hdtSlice := tSelectionOrderedLimitsPhaseSliceTest (GKEK.dT ψ) hdtTest t
    have hdtInt : Integrable (fun x => GKEK.dT ψ (t, x)) μ :=
      hdtSlice.1.continuous.integrable_of_hasCompactSupport hdtSlice.2
    have hsourceSliceInt : Integrable (fun x => source (t, x)) μ := by
      have hsection : Measurable (fun x : GKEK.Phase d => source (t, x)) :=
        hsourceMeas.comp (measurable_const.prodMk measurable_id)
      apply Integrable.of_bound hsection.aestronglyMeasurable (k * C)
      filter_upwards [] with x
      change |κ x * ψ (t, x)| ≤ k * C
      rw [abs_mul]
      exact mul_le_mul (hκBound x) (hψBound (t, x)) (abs_nonneg _) hk.le
    have hopInt := hOpInt t
    have hopZero := hOpZero t
    have hminus :
        ∫ x, (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)) ∂μ =
          -(∫ x, GKEK.dT ψ (t, x) ∂μ) -
            ∫ x, GKEK.adjOp U γ ε ψ (t, x) ∂μ := by
      calc
        _ = (∫ x, -GKEK.dT ψ (t, x) ∂μ) +
            ∫ x, -GKEK.adjOp U γ ε ψ (t, x) ∂μ := integral_add hdtInt.neg hopInt.neg
        _ = _ := by rw [integral_neg, integral_neg]; ring
    calc
      _ = ∫ x, (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)) +
          source (t, x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [one, source]
      _ = (∫ x, -GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) ∂μ) +
          ∫ x, source (t, x) ∂μ := integral_add (hdtInt.neg.sub hopInt) hsourceSliceInt
      _ = _ := by rw [hminus, hopZero]; ring
  have hweakLhs :
      (∫ t in Ioo 0 T, ∫ x, one t x *
        (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + source (t, x))
          ∂μ ∂volume) = ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := by
    calc
      _ = ∫ t in Ioo 0 T,
          (-(∫ x, GKEK.dT ψ (t, x) ∂μ) + ∫ x, source (t, x) ∂μ) ∂volume := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hphase t
      _ = -(∫ t in Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂μ ∂volume) +
          ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := by
            have hAdd := integral_add hDtimeInt.neg hsourceTimeInt
            calc
              _ = (∫ t in Ioo 0 T, -(∫ x, GKEK.dT ψ (t, x) ∂μ) ∂volume) +
                  ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := hAdd
              _ = _ := by rw [integral_neg]
      _ = _ := by rw [htimeZero]; simp
  calc
    _ = ∫ t in Ioo 0 T, ∫ x, source (t, x) ∂μ ∂volume := hweakLhs
    _ ≥ 0 := by
      apply integral_nonneg
      intro t
      exact hsourceNonneg t
    _ = ∫ t in Ioo 0 T, ∫ x,
        (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (t, x) * ψ (t, x) ∂μ ∂volume := by simp

private theorem tSelectionOrderedLimitsTestInitialZero {d : ℕ} {T : ℝ}
    {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (x : GKEK.Phase d) : ψ (0, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  exact (not_lt_of_ge le_rfl) (hψD hz).1.1

private theorem tSelectionOrderedLimitsTestTerminalDisjoint {d : ℕ} {T : ℝ}
    {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  apply Set.disjoint_left.mpr
  intro z hzSupport hzTerminal
  have hzT : z.1 = T := by simpa using hzTerminal.1
  have hztop := (Set.mem_Ioo.mp (hψD hzSupport).1).2
  rw [hzT] at hztop
  exact (lt_irrefl T) hztop

private theorem tSelectionOrderedLimitsSolutionToSubsolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0 hConf
      γ _hγ ε _hε f g κ u) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T f g κ u := by
  have huT := hu.2.2.2.2.2.2.2 T hT
  refine ⟨⟨huT.data.1, huT.data.2, huT.bounded, huT.graph,
    ⟨huT.slice_L2, huT.cont_L2⟩, huT.initial⟩, ?_⟩
  intro ψ hψ hψD _hψNonneg
  have hweak := huT.weak ψ ⟨hψ, tSelectionOrderedLimitsTestTerminalDisjoint hψD⟩
  have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
    have hzero : ∀ x, ψ (0, x) = 0 :=
      fun x => tSelectionOrderedLimitsTestInitialZero hψD x
    have hzeroAE : (fun x => f x * ψ (0, x)) =ᵐ[GKEK.gibbs U ε] fun _ => 0 := by
      filter_upwards [] with x
      simp [hzero x]
    rw [integral_congr_ae hzeroAE]
    simp
  rw [hweak, hinitial]
  simp

set_option linter.style.haveILetI false in
private theorem tSelectionOrderedLimitsFrozenKilledToCauchy {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B)
    (k : ℝ) (hk : 0 < k) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsPenalizedSolution U γ ε B k u) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hU0 hConf γ hγ ε hε
      (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
      (fun x => k * B.indicator (fun _ => 1) x) u := by
  classical
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hfMeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hB.compl
  have hκMeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hB)
  have hData (T : ℝ) (hT : 0 < T) :
      GKEK.IsBoundedKineticCauchyData T f g κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change MemLp f ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hfMeas.aestronglyMeasurable 1
      filter_upwards with x
      by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
    · change MemLp g ⊤ (volume.restrict (Ioo 0 T ×ˢ Set.univ))
      apply memLp_top_of_bound measurable_const.aestronglyMeasurable 0
      exact ae_of_all _ (fun _ => by simp)
    · change MemLp κ ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
      filter_upwards with x
      by_cases hx : x ∈ B
      · simp [κ, hx, abs_of_pos hk]
      · simp [κ, hx, hk.le]
    · filter_upwards with x
      by_cases hx : x ∈ B
      · simp [κ, hx, hk.le]
      · simp [κ, hx]
  have hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, ‖u t x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hu.bdd
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro t ht x
    rw [Real.norm_eq_abs]
    exact (hC t ht x).trans (le_max_left _ _)
  rcases hBound with ⟨C, hCnonneg, hC⟩
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hUlip hConf
  have hStripFinite (T : ℝ) (hT : 0 < T) :
      IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  have hMeasSlice (t : ℝ) : Measurable (fun x => u t x) :=
    hu.meas.comp (measurable_const.prodMk measurable_id)
  have hSliceLp (t T : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (u t) 2 (GKEK.gibbs U ε) := by
    letI instTSelectionOrderedLimitsAdapterSliceGibbsFinite :
        IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
    apply MemLp.of_bound (hMeasSlice t).aestronglyMeasurable C
    filter_upwards with x
    exact hC t ht.1 x
  change GKEK.MeasurableOnDomain Set.univ f ∧
    GKEK.MeasurableOnDomain Set.univ κ ∧
    GKEK.MeasurableOnDomain (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
    GKEK.EssentiallyBoundedOn volume Set.univ f ∧
    GKEK.EssentiallyBoundedOn volume Set.univ κ ∧
    GKEK.EssentiallyBoundedOn volume (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
    (∀ᵐ x ∂volume, 0 ≤ κ x) ∧
    ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun x : {x // x ∈ Set.univ} => f x.1)
    exact hfMeas.comp measurable_subtype_coe
  · change Measurable (fun x : {x // x ∈ Set.univ} => κ x.1)
    exact hκMeas.comp measurable_subtype_coe
  · change Measurable (fun z : {z // z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g z.1)
    exact measurable_const
  · exact (hData 1 (by norm_num)).1
  · exact (hData 1 (by norm_num)).2.2.1
  · change MemLp g ⊤ (volume.restrict (Ioi 0 ×ˢ Set.univ))
    apply memLp_top_of_bound measurable_const.aestronglyMeasurable 0
    exact ae_of_all _ (fun _ => by simp)
  · filter_upwards with x
    by_cases hx : x ∈ B <;> simp [κ, hx, hk.le]
  · intro T hT
    letI instTSelectionOrderedLimitsAdapterGibbsFinite :
        IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
    letI instTSelectionOrderedLimitsAdapterStripFinite :
        IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
      hStripFinite T hT
    have hBounded : GKEK.EssentiallyBoundedOn volume
        (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry u) := by
      change MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      apply memLp_top_of_bound hu.meas.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
      exact hC z.1 hz.1.1 z.2
    have hGraph : GKEK.KineticCauchyGraphSpace U ε T u := by
      rcases hu.grad with ⟨G, hGmeas, hGenergy, hGweak⟩
      let Gsp : ℝ × GKEK.Phase d → GKEK.Pos d := Function.uncurry G
      have hGmem := tSelectionOrderedLimitsGradientMemLp U ε T Gsp hT hGmeas
        (hGenergy T hT.le)
      have huStripMem : MemLp (Function.uncurry u) 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
        apply MemLp.of_bound hu.meas.aestronglyMeasurable C
        have hboundMeas : MeasurableSet {z : ℝ × GKEK.Phase d |
            ‖Function.uncurry u z‖ ≤ C} := by
          change MeasurableSet ((fun z : ℝ × GKEK.Phase d =>
            ‖Function.uncurry u z‖) ⁻¹' Iic C)
          exact hu.meas.norm measurableSet_Iic
        rw [Measure.ae_prod_iff_ae_ae hboundMeas]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        filter_upwards [] with x
        exact hC t (le_of_lt ht.1) x
      let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
      have hDopen : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
      have hWlocal : GKEK.LocallyMemLpOn volume D (Function.uncurry u) := by
        intro K hK hKD
        obtain ⟨a, ha, hdom⟩ := tSelectionOrderedLimitsVolumeRestrictCompactLE
          U ε T hUlip K hK hKD
        exact huStripMem.of_measure_le_smul
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)) hdom
      have hGlocal : GKEK.LocallyMemLpOn volume D Gsp := by
        intro K hK hKD
        obtain ⟨a, ha, hdom⟩ := tSelectionOrderedLimitsVolumeRestrictCompactLE
          U ε T hUlip K hK hKD
        exact hGmem.of_measure_le_smul
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)) hdom
      have hULoc := tSelectionOrderedLimitsLocallyIntegrableOfLocallyMemLp
        D hDopen (Function.uncurry u) hWlocal
      have hGLoc := tSelectionOrderedLimitsLocallyIntegrableOfLocallyMemLp
        D hDopen Gsp hGlocal
      refine ⟨Gsp, huStripMem, hGmem, ?_⟩
      refine ⟨hDopen, hGmeas.aestronglyMeasurable, hWlocal, hGlocal, ?_⟩
      intro φ hφ hφD i
      let K : Set (ℝ × GKEK.Phase d) := tsupport φ
      let fL : ℝ × GKEK.Phase d → GKEK.Pos d :=
        fun z => Function.uncurry u z • GKEK.gradP φ z
      let fR : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => φ z • Gsp z
      have hK : IsCompact K := hφ.2
      have hGradCont : Continuous (GKEK.gradP φ) :=
        (tSelectionOrderedLimitsGradPSmooth φ hφ.1).continuous
      have hGradSupport : tsupport (GKEK.gradP φ) ⊆ K :=
        tSelectionOrderedLimitsTsupportOfZeroOff
          (fun z hz => tSelectionOrderedLimitsGradPZeroOff φ z hz)
      have hGradZero : ∀ z ∉ D, GKEK.gradP φ z = 0 := by
        intro z hz
        exact image_eq_zero_of_notMem_tsupport
          (fun hz' => hz (hφD (hGradSupport hz')))
      have hφZero : ∀ z ∉ D, φ z = 0 := by
        intro z hz
        exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφD hz'))
      have hfLLoc : LocallyIntegrableOn fL D volume := by
        exact LocallyIntegrableOn.smul_continuousOn hDopen.isLocallyClosed hULoc
          hGradCont.continuousOn
      have hfRLoc : LocallyIntegrableOn fR D volume := by
        exact LocallyIntegrableOn.continuousOn_smul hDopen.isLocallyClosed hGLoc
          hφ.1.continuous.continuousOn
      have hfLOn : IntegrableOn fL K volume := hfLLoc.integrableOn_compact_subset hφD hK
      have hfROn : IntegrableOn fR K volume := hfRLoc.integrableOn_compact_subset hφD hK
      have hfLSupp : Function.support fL ⊆ K := by
        exact (subset_tsupport fL).trans
          ((tsupport_smul_subset_right (Function.uncurry u) (GKEK.gradP φ)).trans
            hGradSupport)
      have hfRSupp : Function.support fR ⊆ K := by
        exact (subset_tsupport fR).trans (tsupport_smul_subset_left φ Gsp)
      have hfLInt : Integrable fL volume :=
        (integrableOn_iff_integrable_of_support_subset hfLSupp).mp hfLOn
      have hfRInt : Integrable fR volume :=
        (integrableOn_iff_integrable_of_support_subset hfRSupp).mp hfROn
      have hφpositive : tsupport φ ⊆ Ioi 0 ×ˢ Set.univ := by
        intro z hz
        exact ⟨(Set.mem_Ioo.mp (hφD hz).1).1, Set.mem_univ _⟩
      have hWeakEq := hGweak φ hφ hφpositive
      have hcoord : ∫ z, Function.uncurry u z * GKEK.gradP φ z i ∂volume =
          -∫ z, φ z * (Gsp z).ofLp i ∂volume := by
        have hproj := congrArg (fun v : GKEK.Pos d => v i) hWeakEq
        change (EuclideanSpace.proj i) (∫ z, fL z ∂volume) =
            (EuclideanSpace.proj i) (-(∫ z, fR z ∂volume)) at hproj
        simp only [map_neg] at hproj
        rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfLInt,
          ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfRInt] at hproj
        simpa [fL, fR, EuclideanSpace.proj, PiLp.proj_apply] using hproj
      have hfullLeft :
          ∫ z, Function.uncurry u z * GKEK.gradP φ z i ∂volume =
            ∫ z in D, Function.uncurry u z *
              GKEK.spacetimeMomentumPartial φ i z ∂volume := by
        calc
          _ = ∫ z in D, Function.uncurry u z * GKEK.gradP φ z i ∂volume := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
            intro z hz
            simp [hGradZero z hz]
          _ = _ := by
            apply setIntegral_congr_fun hDopen.measurableSet
            intro z hz
            exact congrArg (fun a : ℝ => Function.uncurry u z * a)
              (tSelectionOrderedLimitsGradPComponent φ z i)
      have hfullRight :
          ∫ z, φ z * (Gsp z).ofLp i ∂volume =
            ∫ z in D, (Gsp z).ofLp i * φ z ∂volume := by
        calc
          _ = ∫ z, (Gsp z).ofLp i * φ z ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            ring
          _ = _ := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
            intro z hz
            simp [hφZero z hz]
      calc
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
            Function.uncurry u z * GKEK.spacetimeMomentumPartial φ i z ∂volume
            = ∫ z in D, Function.uncurry u z *
                GKEK.spacetimeMomentumPartial φ i z ∂volume := rfl
        _ = ∫ z, Function.uncurry u z * GKEK.gradP φ z i ∂volume := hfullLeft.symm
        _ = -∫ z, φ z * (Gsp z).ofLp i ∂volume := hcoord
        _ = -∫ z in D, (Gsp z).ofLp i * φ z ∂volume := by rw [hfullRight]
    have hWeak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u := by
      intro ψ hψ
      rcases hψ with ⟨hψtest, hψterminal⟩
      obtain ⟨δ, hδ, hδT, ψc, hψcTest, hbelow, habove, hband, hzero⟩ :=
        tSelectionOrderedLimitsCutTestAtT T hT ψ hψtest hψterminal
      let Hcut : ℝ → ℝ := fun t => ∫ x,
        u t x * (-GKEK.dT ψc (t, x) - GKEK.adjOp U γ ε ψc (t, x) + κ x * ψc (t, x))
          ∂GKEK.gibbs U ε
      let H : ℝ → ℝ := fun t => ∫ x,
        u t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
          ∂GKEK.gibbs U ε
      have hnearBelow (z : ℝ × GKEK.Phase d) (ht : z.1 < T) :
          ψc =ᶠ[𝓝 z] ψ := by
        have hopen : IsOpen {y : ℝ × GKEK.Phase d | y.1 < T} :=
          isOpen_lt continuous_fst continuous_const
        filter_upwards [hopen.mem_nhds ht] with y hy
        exact hbelow y hy
      have hnearAbove (z : ℝ × GKEK.Phase d) (ht : T ≤ z.1) :
          ψc =ᶠ[𝓝 z] (fun _ => 0) := by
        let V : Set (ℝ × GKEK.Phase d) := {y | T - δ < y.1}
        have hVopen : IsOpen V := by
          dsimp [V]
          exact isOpen_lt continuous_const continuous_fst
        have hzV : z ∈ V := by
          dsimp [V]
          linarith
        filter_upwards [hVopen.mem_nhds hzV] with y hy
        by_cases hyt : y.1 < T
        · exact hband y hy hyt
        · exact habove y (le_of_not_gt hyt)
      have hHbelow (t : ℝ) (ht0 : 0 < t) (htT : t < T) : Hcut t = H t := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hdiff := tSelectionOrderedLimitsDifferentialCongr ψc ψ (t, x)
          (hnearBelow (t, x) htT)
        have hadj : GKEK.adjOp U γ ε ψc (t, x) = GKEK.adjOp U γ ε ψ (t, x) := by
          simp [GKEK.adjOp, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2]
        simp [hbelow (t, x) htT, hdiff.1, hadj]
      have hHabove (t : ℝ) (htT : T ≤ t) : Hcut t = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [] with x
        have hdiff := tSelectionOrderedLimitsDifferentialCongr ψc (fun _ => 0)
          (t, x) (hnearAbove (t, x) htT)
        have hadj : GKEK.adjOp U γ ε ψc (t, x) = 0 := by
          rw [GKEK.adjOp, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2]
          simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
        have hdt : GKEK.dT ψc (t, x) = 0 := by
          calc
            _ = GKEK.dT (fun _ => (0 : ℝ)) (t, x) := hdiff.1
            _ = 0 := by simp [GKEK.dT]
        have hψc0 := habove (t, x) htT
        rw [hdt, hadj, hψc0]
        simp
      have htotal :
          (∫ t in Ioi 0, Hcut t ∂volume) = ∫ t in Ioo 0 T, H t ∂volume := by
        calc
          _ = ∫ t in Ioi 0,
              (Ioo 0 T).indicator H t ∂volume := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            by_cases htT : t < T
            · rw [hHbelow t ht htT]
              have hmem : t ∈ Ioo 0 T := ⟨ht, htT⟩
              simp [Set.indicator, hmem]
            · have htT' : T ≤ t := le_of_not_gt htT
              rw [hHabove t htT']
              simp [Set.indicator, Set.mem_Ioo, htT']
          _ = ∫ t in Ioo 0 T, H t ∂volume := by
            rw [integral_indicator measurableSet_Ioo]
            rw [Measure.restrict_restrict measurableSet_Ioo]
            rw [Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
      have hFrozen := hu.weak ψc hψcTest
      calc
        (∫ t in Ioo 0 T, H t ∂volume) = ∫ t in Ioi 0, Hcut t ∂volume := htotal.symm
        _ = ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x * ψc (0, x)
              ∂GKEK.gibbs U ε := by
          simpa [Hcut, κ, Pi.one_def, GKEK.gibbsAdjointTestOperator] using hFrozen
        _ = ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [f, hzero x]
        _ = (∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x)
              ∂GKEK.gibbs U ε ∂volume) +
            ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by simp [g]
    refine ⟨⟨hT, hData T hT⟩, hBounded, hu.init, hGraph, ?_, ?_, hWeak⟩
    · intro t ht
      exact hSliceLp t T ht
    · intro t₀ ht₀
      exact (hu.cont_L2 t₀ ht₀.1).mono_left
        (nhdsWithin_mono t₀ Icc_subset_Ici_self)

private theorem tSelectionOrderedLimitsGibbsAEComparisons {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w k)) :
    (∀ k > 0, ∀ t > 0, 0 ≤ᵐ[GKEK.gibbs U ε] (w k t)) ∧
    (∀ k > 0, ∀ t > 0, (w k t) ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1)) ∧
    (∀ k₁ k₂, 0 < k₁ → k₁ ≤ k₂ → ∀ t > 0,
      (w k₂ t) ≤ᵐ[GKEK.gibbs U ε] (w k₁ t)) := by
  classical
  have hBmeas := tSelectionOrderedLimitsTerminalMeasurable U lam qb B hB
  rcases tSelectionOrderedLimitsStandingData U qa qb hU with ⟨hd, _, hConf⟩
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let absorption : ℝ → GKEK.Phase d → ℝ :=
    fun k x => k * B.indicator (fun _ => (1 : ℝ)) x
  have hSolution (k : ℝ) (hk : 0 < k) :
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU.lip hU.nonneg hConf
        γ hγ ε hε f g (absorption k) (w k) := by
    simpa [f, g, absorption] using
      tSelectionOrderedLimitsFrozenKilledToCauchy U hU.lip hU.nonneg hConf
        γ ε hγ hε B hBmeas k hk (w k) (hw k hk)
  have hCompare := GKEK.Internal.Wells.cauchy_comparison hd .forward U
    hU.lip hU.nonneg hConf γ ε hγ hε
  have hfNonneg : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hgNonneg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z := by
    filter_upwards [] with z
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk t ht
    have hZero := tSelectionOrderedLimitsZeroWellsSolution U hU.lip hU.nonneg hConf γ ε
      hγ hε B hBmeas k hk
    have hLower := hCompare.1 (fun _ => (0 : ℝ)) f (fun _ => (0 : ℝ)) g
      (absorption k) (fun _ _ => (0 : ℝ)) (w k)
      (by filter_upwards [] with x; exact hfNonneg x)
      (by filter_upwards [] with z; rfl)
      hZero (hSolution k hk) t (le_of_lt ht)
    change (fun _ : GKEK.Phase d => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] (w k t) at hLower
    exact hLower
  · intro k hk t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Icc 0 T := by
      refine ⟨le_of_lt ht, ?_⟩
      dsimp [T]
      linarith
    have hsol := hSolution k hk
    have hsub := tSelectionOrderedLimitsSolutionToSubsolution U hU.lip hU.nonneg hConf
      γ ε T hγ hε hT f g (absorption k) (w k) hsol
    have hone := tSelectionOrderedLimitsConstantOneSupersolution U γ ε k T
      hγ hε hk hT hU.lip hConf B hBmeas
    have hfOne : ∀ᵐ x ∂GKEK.gibbs U ε, f x ≤ (fun _ => (1 : ℝ)) x := by
      filter_upwards [] with x
      by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
    have hgOrder : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod
        (GKEK.gibbs U ε)), g z ≤ 0 := by
      filter_upwards [] with z
      rfl
    have hUpper := GKEK.Internal.Cauchy.pdeKineticEvolutionComparison hd U γ ε T
      hγ hε hT hU.lip hU.nonneg hConf f (fun _ => (1 : ℝ)) g g (absorption k)
      (w k) (fun _ _ => (1 : ℝ)) hsub hone hfOne hgOrder
    exact hUpper t htT
  · intro k₁ k₂ hk₁ hk₁₂ t ht
    have hOrder := hCompare.2.2 f g (absorption k₂) (absorption k₁)
      (w k₂) (w k₁) hfNonneg hgNonneg
      (by
        intro x
        by_cases hx : x ∈ B
        · simp [absorption, hx, hk₁₂]
        · simp [absorption, hx])
      (hSolution k₂ (lt_of_lt_of_le hk₁ hk₁₂)) (hSolution k₁ hk₁)
      t (le_of_lt ht)
    simpa using hOrder

/-- The ordered limits step in the proof of equation (eq:ek-t-selection): the killed penalized
solutions have the pointwise range and penalty ordering, and their ordered-time integrals have the
fixed-time and terminal hitting-time limits. -/
theorem tSelectionOrderedLimits {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w k)) :
    (∀ k > 0, ∀ t > 0, ∀ x, 0 ≤ w k t x ∧ w k t x ≤ 1) ∧
    (∀ k₁ k₂, 0 < k₁ → k₁ ≤ k₂ → ∀ t > 0, ∀ x, w k₂ t x ≤ w k₁ t x) ∧
    (∀ t : ℝ≥0, ∀ x,
      let inner := ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x)
      0 ≤ inner ∧ inner ≤ ENNReal.ofReal t ∧
        Filter.Tendsto
          (fun k : {k : ℝ // 0 < k} =>
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x))
          atTop (nhds inner)) ∧
    (∀ x, Monotone (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x))) ∧
    ∀ x, Filter.Tendsto
      (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x))
      atTop (nhds (GKEK.Raw.hitTime w x)) := by
  have hAE := tSelectionOrderedLimitsGibbsAEComparisons U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw
  exact tSelectionOrderedLimitsOfGibbsAEComparisons U qa qb hU γ ε B w hw
    hAE.1 hAE.2.1 hAE.2.2

end GKEK.Internal.Assembly

end
