/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Foundations.WeakSolutions

/-! # Compact cutoff integrability for the thermal Harnack note -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem poissonHarnackCutoffIntegrability_gibbsBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (ε : ℝ)
    (_hε : 0 < ε)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧
      (GKEK.gibbs U ε).restrict K ≤ c • volume.restrict K := by
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
      exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp
      (((hU_lip.continuous.comp hq).add
        ((continuous_norm.comp hp).pow 2 |>.div_const 2)).neg.div_const ε)
  have hρK : IsCompact ((GKEK.gibbsDensity U ε) '' K) :=
    hK.image_of_continuousOn hρ.continuousOn
  obtain ⟨R, hR⟩ := hρK.isBounded.subset_ball (0 : ℝ)
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρbound : ∀ x ∈ K, GKEK.gibbsDensity U ε x ≤ M := by
    intro x hx
    have hxball : GKEK.gibbsDensity U ε x ∈ Metric.ball (0 : ℝ) R := hR ⟨x, hx, rfl⟩
    have hxnorm : ‖GKEK.gibbsDensity U ε x‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxball
    have hxabs : |GKEK.gibbsDensity U ε x| < R := by
      simpa [Real.norm_eq_abs] using hxnorm
    exact (le_abs_self _).trans (le_of_lt hxabs) |>.trans (le_max_left _ _)
  let c : ℝ≥0∞ := ENNReal.ofReal M
  have hc : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hden : ∀ᵐ x ∂(volume.restrict K),
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≤ c := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    exact ENNReal.ofReal_le_ofReal (hρbound x hx)
  refine ⟨c, hc, ?_⟩
  change (volume.withDensity
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x))).restrict K ≤ _
  rw [restrict_withDensity hKmeas]
  calc
    _ ≤ (volume.restrict K).withDensity (fun _ => c) := withDensity_mono hden
    _ = c • volume.restrict K := by rw [withDensity_const]

/-- The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness). This
compact-support integrability step is used in the thermal Harnack proof note and in the cutoff
logarithmic identity. -/
theorem poisson_harnack_cutoff_integrability {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (χ T : GKEK.Phase d → ℝ) (hχcont : Continuous χ)
    (hχcompact : HasCompactSupport χ) (hχD : tsupport χ ⊆ D)
    (hTcont : ContinuousOn T D) (hTnonneg : ∀ x ∈ D, 0 ≤ T x)
    (δ : ℝ) (hδ : 0 < δ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) :
    IntegrableOn (fun x => χ x ^ 2 / (T x + δ)) D (GKEK.gibbs U ε) ∧
      MemLp (fun x => χ x • G x) 2 ((GKEK.gibbs U ε).restrict D) := by
  let K := tsupport χ
  have hKcompact : IsCompact K := hχcompact.isCompact
  have hKD : K ⊆ D := hχD
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  have hdenom : ∀ x ∈ K, T x + δ ≠ 0 := by
    intro x hx
    have hTx := hTnonneg x (hKD hx)
    linarith
  have hdenomCont : ContinuousOn (fun x => T x + δ) K := by
    exact (hTcont.add continuousOn_const).mono hKD
  have hrecipCont : ContinuousOn (fun x => χ x ^ 2 / (T x + δ)) K :=
    (hχcont.pow 2).continuousOn.div hdenomCont hdenom
  have hrecipVol : IntegrableOn (fun x => χ x ^ 2 / (T x + δ)) K volume :=
    hrecipCont.integrableOn_compact hKcompact
  obtain ⟨cGibbs, hcGibbs, hmeasureGibbs⟩ :=
    poissonHarnackCutoffIntegrability_gibbsBoundOnCompact U hU_lip ε hε K hKcompact
  have hrecipWeightedK : Integrable (fun x => χ x ^ 2 / (T x + δ))
      ((GKEK.gibbs U ε).restrict K) := by
    exact hrecipVol.of_measure_le_smul hcGibbs hmeasureGibbs
  have hrecipWeightedOn : IntegrableOn (fun x => χ x ^ 2 / (T x + δ)) K
      (GKEK.gibbs U ε) := by
    simpa [IntegrableOn] using hrecipWeightedK
  have hrecipSupport : Function.support (fun x => χ x ^ 2 / (T x + δ)) ⊆ K := by
    intro x hx
    have hχx : χ x ≠ 0 := by
      intro hχx
      apply hx
      simp [hχx]
    exact subset_closure (Function.mem_support.mpr hχx)
  have hrecipGlobal : Integrable (fun x => χ x ^ 2 / (T x + δ)) (GKEK.gibbs U ε) :=
    (integrableOn_iff_integrable_of_support_subset hrecipSupport).mp hrecipWeightedOn
  have hrecip : IntegrableOn (fun x => χ x ^ 2 / (T x + δ)) D
      (GKEK.gibbs U ε) := by
    simpa [IntegrableOn] using hrecipGlobal.restrict
  have hGvol : MemLp G 2 (volume.restrict K) := hG K hKcompact hKD
  have hχvol : MemLp χ ⊤ (volume.restrict K) := by
    have hχglobal : MemLp χ ⊤ volume :=
      hχcont.memLp_top_of_hasCompactSupport hχcompact volume
    exact hχglobal.mono_measure Measure.restrict_le_self
  have hχGvol : MemLp (fun x => χ x • G x) 2 (volume.restrict K) :=
    hχvol.smul hGvol
  have hχGweightedK : MemLp (fun x => χ x • G x) 2
      ((GKEK.gibbs U ε).restrict K) :=
    hχGvol.of_measure_le_smul hcGibbs hmeasureGibbs
  have hχGweightedDK : MemLp (fun x => χ x • G x) 2
      ((GKEK.gibbs U ε).restrict (D ∩ K)) :=
    hχGweightedK.mono_measure
      (Measure.restrict_mono_set (μ := GKEK.gibbs U ε) inter_subset_right)
  have hχGindicator : MemLp (K.indicator (fun x => χ x • G x)) 2
      ((GKEK.gibbs U ε).restrict D) := by
    rw [memLp_indicator_iff_restrict hKmeas.nullMeasurableSet]
    rw [Measure.restrict_restrict hKmeas, inter_comm]
    exact hχGweightedDK
  have hχzero : ∀ x ∉ K, χ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (subset_closure (Function.mem_support.mpr hne))
  have hχGindicatorEq : (fun x => χ x • G x) =
      K.indicator (fun x => χ x • G x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hχzero x hx]
  have hχG : MemLp (fun x => χ x • G x) 2 ((GKEK.gibbs U ε).restrict D) :=
    (memLp_congr_ae (Filter.Eventually.of_forall fun x => congrFun hχGindicatorEq x)).2
      hχGindicator
  exact ⟨hrecip, hχG⟩

end GKEK.Internal.Wells

end
