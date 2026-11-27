/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutator
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ScalarSourceLp
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ForceLp
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.GibbsSlabLp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Local `L²` bounds for the duality mollification errors -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); the mollified source, its
commutator correction, and the force commutator have the compact-window `L²` bounds and convergences
needed in the reversed-time duality argument. -/
theorem dualityCutoffMollifiedErrorsLp {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (u r : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn volume (Ioo 0 T ×ˢ univ) u)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)))
    (K : Set (Phase d)) (hK : IsCompact K) (s b : ℝ) (hs : 0 < s) (hb : b < T)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {a : ℝ // 0 < a}) (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    let μ := (volume.restrict (Ioo s b)).prod (volume.restrict K)
    let E := fun n (z : ℝ × Phase d) =>
      spacetimePhaseMollify φ (δ n) r z.1 z.2 - commutator u direction γ φ (δ n) z.1 z.2
    let F := fun n (z : ℝ × Phase d) => forceCommutator U φ (δ n) u z.1 z.2
    ((∀ n, MemLp (E n) 2 μ) ∧ MemLp r 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => E n z - r z) 2 μ) atTop (𝓝 0)) ∧
      ((∀ n, MemLp (F n) 2 μ) ∧
        Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0)) := by
  classical
  by_cases hsb : s < b
  · let μ : Measure (ℝ × Phase d) :=
      (volume.restrict (Ioo s b)).prod (volume.restrict K)
    let Kc : Set (ℝ × Phase d) := Icc s b ×ˢ K
    have hIopen : IsOpen (Ioo (0 : ℝ) T) := isOpen_Ioo
    have hIwindow : Ioo s b ⊆ Ioo (0 : ℝ) T := by
      intro τ hτ
      exact ⟨lt_trans hs hτ.1, lt_trans hτ.2 hb⟩
    have hIccwindow : Icc s b ⊆ Ioo (0 : ℝ) T := by
      intro τ hτ
      exact ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 hb⟩
    have hKc : IsCompact Kc := isCompact_Icc.prod hK
    have hKcI : Kc ⊆ Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)) := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      exact ⟨hIccwindow hτ, Set.mem_univ x⟩
    have hμKc : μ ≤ volume.restrict Kc := by
      change (volume.restrict (Ioo s b)).prod (volume.restrict K) ≤
        volume.restrict (Icc s b ×ˢ K)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
      apply Measure.restrict_mono_set
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      exact ⟨⟨hτ.1.le, hτ.2.le⟩, hx⟩
    have hμFull : μ ≤ (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) :=
      Measure.prod_mono (Measure.restrict_mono_set (μ := volume) hIwindow) le_rfl
    have huProd : LocallyMemLpOn (volume.prod volume)
        (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) u := by
      simpa only [← Measure.volume_eq_prod ℝ (Phase d)] using hu
    have hrProd : LocallyMemLpOn (volume.prod volume)
        (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) r := by
      intro C hC hCI
      let X : Set (Phase d) := Prod.snd '' C
      have hX : IsCompact X := hC.image continuous_snd
      have hCX : C ⊆ Ioo (0 : ℝ) T ×ˢ X := by
        intro z hz
        exact ⟨(hCI hz).1, ⟨z, hz, rfl⟩⟩
      obtain ⟨m, M, hm, _hmM, hρ⟩ := gibbsDensityLocalBounds U ε hε hLip X hX
      have hrX := (lionsForcePairingGibbsSlabLp U ε T m hε hLip hm X
        hX.measurableSet (fun x hx => (hρ x hx).1) r hr).1
      have hCmeasure : (volume.prod volume).restrict C ≤
          (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict X) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
        exact Measure.restrict_mono_set (μ := volume) hCX
      exact hrX.mono_measure hCmeasure
    have hUloc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
      simpa [GKEK.projQ] using hLip.locallyLipschitzOn
    have hEcompact (n : ℕ) : MemLp
        (fun z : ℝ × Phase d =>
          spacetimePhaseMollify φ (δ n) r z.1 z.2 -
            commutator u direction γ φ (δ n) z.1 z.2)
        2 (volume.restrict Kc) := by
      apply localChainMollifiedScalarSourceMemLp γ direction (Ioo 0 T) univ isOpen_univ
        φ hφ (δ n) u r huProd hrProd Kc hKc
      intro z hz
      have hz' := hKcI hz
      exact ⟨hz'.1, by simp [phaseδInterior]⟩
    have hFcompact (n : ℕ) : MemLp
        (fun z : ℝ × Phase d => forceCommutator U φ (δ n) u z.1 z.2)
        2 (volume.restrict Kc) := by
      exact (localChainMollifiedForceMemLp U (Ioo 0 T) univ isOpen_univ hUloc
        φ hφ (δ n) u huProd Kc hKc (by
          intro z hz
          have hz' := hKcI hz
          exact ⟨hz'.1, by simp [phaseδInterior]⟩)).1
    let E : ℕ → ℝ × Phase d → ℝ := fun n z =>
      spacetimePhaseMollify φ (δ n) r z.1 z.2 - commutator u direction γ φ (δ n) z.1 z.2
    let F : ℕ → ℝ × Phase d → Pos d := fun n z =>
      forceCommutator U φ (δ n) u z.1 z.2
    have hEmem : ∀ n, MemLp (E n) 2 μ := by
      intro n
      exact (hEcompact n).mono_measure hμKc
    have hFmem : ∀ n, MemLp (F n) 2 μ := by
      intro n
      exact (hFcompact n).mono_measure hμKc
    obtain ⟨a, A, ha, _haa, hρK⟩ := gibbsDensityLocalBounds U ε hε hLip K hK
    have hrμ := (lionsForcePairingGibbsSlabLp U ε T a hε hLip ha K
      hK.measurableSet (fun x hx => (hρK x hx).1) r hr).1
    have hrWindow : MemLp r 2 μ := hrμ.mono_measure hμFull
    have hMollifyFull := lionsFullSlabMollifyConvergesLocalSequence U ε T hLip hK
      r hr φ hφ δ hδ
    have hMollify : Tendsto
        (fun n => eLpNorm
          (fun z : ℝ × Phase d => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z)
          2 μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hMollifyFull (.of_forall fun _ => bot_le) ?_
      filter_upwards with n
      exact eLpNorm_mono_measure _ hμFull
    obtain ⟨_, _, hcommData⟩ := commutatorLemma hd γ hγ φ hφ
    rcases hcommData with ⟨_, hcommForall⟩
    rcases hcommForall U ε hε direction with ⟨hcommParts, _⟩
    rcases hcommParts with ⟨_, _, _, _, _, _, _, hcompact, _⟩
    have hCommNorm : Tendsto
        (fun n => eLpNorm
          (fun z : ℝ × Phase d => commutator u direction γ φ (δ n) z.1 z.2) 2 μ)
        atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro c hc
        exact Filter.Eventually.of_forall fun _ =>
          False.elim ((not_lt_of_ge bot_le) hc)
      · intro η hη
        obtain ⟨δ₀, hδ₀, hbound⟩ := hcompact (Ioo 0 T) hIopen univ isOpen_univ
          hUloc u huProd Kc hKc hKcI η hη
        have hsmall : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
          hδ.eventually (Iio_mem_nhds hδ₀)
        filter_upwards [hsmall] with n hn
        calc
          eLpNorm (fun z : ℝ × Phase d => commutator u direction γ φ (δ n) z.1 z.2)
              2 μ ≤ eLpNorm
                (fun z : ℝ × Phase d => commutator u direction γ φ (δ n) z.1 z.2)
                2 (volume.restrict Kc) := eLpNorm_mono_measure _ hμKc
          _ < η := (hbound (δ n) hn).2.1
    have hForceNorm : Tendsto
        (fun n => eLpNorm (fun z : ℝ × Phase d => ‖F n z‖) 2 μ)
        atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro c hc
        exact Filter.Eventually.of_forall fun _ =>
          False.elim ((not_lt_of_ge bot_le) hc)
      · intro η hη
        obtain ⟨δ₀, hδ₀, hbound⟩ := hcompact (Ioo 0 T) hIopen univ isOpen_univ
          hUloc u huProd Kc hKc hKcI η hη
        have hsmall : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
          hδ.eventually (Iio_mem_nhds hδ₀)
        filter_upwards [hsmall] with n hn
        calc
          eLpNorm (fun z : ℝ × Phase d => ‖F n z‖) 2 μ ≤
              eLpNorm (fun z : ℝ × Phase d => ‖F n z‖) 2
                (volume.restrict Kc) := eLpNorm_mono_measure _ hμKc
          _ < η := by simpa [F] using (hbound (δ n) hn).2.2
    have hFconv : Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
      apply Filter.Tendsto.congr' ?_ hForceNorm
      filter_upwards with n
      exact eLpNorm_norm (F n) (hFmem n).aestronglyMeasurable
    have hsum : Tendsto
        (fun n => eLpNorm
          (fun z : ℝ × Phase d => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z)
          2 μ + eLpNorm
            (fun z : ℝ × Phase d => commutator u direction γ φ (δ n) z.1 z.2) 2 μ)
        atTop (𝓝 0) := by simpa using hMollify.add hCommNorm
    have hEconv : Tendsto (fun n => eLpNorm (fun z => E n z - r z) 2 μ)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hsum (.of_forall fun _ => bot_le) ?_
      filter_upwards with n
      calc
        eLpNorm (fun z => E n z - r z) 2 μ =
            eLpNorm (fun z =>
              (spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z) -
                commutator u direction γ φ (δ n) z.1 z.2) 2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards [] with z
          simp [E]
          ring
        _ ≤ eLpNorm
              (fun z : ℝ × Phase d => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z)
              2 μ + eLpNorm
                (fun z : ℝ × Phase d => commutator u direction γ φ (δ n) z.1 z.2)
              2 μ := by
          exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine ⟨⟨hEmem, hrWindow, hEconv⟩, ⟨hFmem, hFconv⟩⟩
  · have hIempty : Ioo s b = ∅ := by
      ext τ
      simp [not_lt_of_ge (le_of_not_gt hsb)]
    simp [hIempty]

end GKEK.Internal.Cauchy
