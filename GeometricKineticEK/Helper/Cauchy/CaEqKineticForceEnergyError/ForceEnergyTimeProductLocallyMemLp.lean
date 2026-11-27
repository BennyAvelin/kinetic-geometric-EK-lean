/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Local `L²` under a nonvanishing time factor
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem forceEnergyExistsTimeInterval (b : ℝ → ℝ) (hb : Continuous b)
    (hbne : ∃ t, b t ≠ 0) :
    ∃ I : Set ℝ, IsCompact I ∧ MeasurableSet I ∧ 0 < volume I ∧
      volume I < ∞ ∧ ∀ t ∈ I, b t ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := hbne
  have hnorm : 0 < ‖b t₀‖ := norm_pos_iff.mpr ht₀
  have hopen : IsOpen (b ⁻¹' Metric.ball (b t₀) (‖b t₀‖ / 2)) :=
    Metric.isOpen_ball.preimage hb
  have ht₀ball : t₀ ∈ b ⁻¹' Metric.ball (b t₀) (‖b t₀‖ / 2) := by
    change b t₀ ∈ Metric.ball (b t₀) (‖b t₀‖ / 2)
    rw [Metric.mem_ball, dist_self]
    exact half_pos hnorm
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀ball
  let I : Set ℝ := Icc (t₀ - r / 2) (t₀ + r / 2)
  have hI : IsCompact I := isCompact_Icc
  have hImeas : MeasurableSet I := hI.measurableSet
  have hIvol : 0 < volume I := by
    rw [show I = Icc (t₀ - r / 2) (t₀ + r / 2) from rfl, Real.volume_Icc]
    apply ENNReal.ofReal_pos.mpr
    linarith
  have hIvolTop : volume I < ∞ := hI.measure_lt_top
  have hIball : ∀ t ∈ I, t ∈ Metric.ball t₀ r := by
    intro t ht
    change t₀ - r / 2 ≤ t ∧ t ≤ t₀ + r / 2 at ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hB : ∀ t ∈ I, b t ≠ 0 := by
    intro t ht hzero
    have hdiff := Metric.mem_ball.mp (hrsub (hIball t ht))
    rw [dist_eq_norm, hzero, zero_sub, norm_neg] at hdiff
    linarith [hnorm]
  exact ⟨I, hI, hImeas, hIvol, hIvolTop, hB⟩

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); time multiplication by a
continuous factor that is nonzero somewhere preserves local `L²` in both directions. -/
theorem forceEnergyTimeProductLocallyMemLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (Phase d)) (f : Phase d → E) (b : ℝ → ℝ)
    (hb : Continuous b) (hbne : ∃ t, b t ≠ 0) :
    LocallyMemLpOn volume D f ↔
      LocallyMemLpOn volume (univ ×ˢ D)
        (fun z : ℝ × Phase d => b z.1 • f z.2) := by
  constructor
  · intro hf S hS hSD
    let Kt : Set ℝ := Prod.fst '' S
    let Kx : Set (Phase d) := Prod.snd '' S
    have hKt : IsCompact Kt := hS.image continuous_fst
    have hKx : IsCompact Kx := hS.image continuous_snd
    have hKxD : Kx ⊆ D := by
      rintro x ⟨z, hz, rfl⟩
      exact (hSD hz).2
    have hSK : S ⊆ Kt ×ˢ Kx := by
      rintro ⟨t, x⟩ hz
      exact ⟨⟨(t, x), hz, rfl⟩, ⟨(t, x), hz, rfl⟩⟩
    have hfK : MemLp f 2 (volume.restrict Kx) := hf Kx hKx hKxD
    have hbKt : ContinuousOn b Kt :=
      (continuousOn_univ.mpr hb).mono (subset_univ Kt)
    obtain ⟨B, hB⟩ := hKt.exists_bound_of_continuousOn hbKt
    let μT : Measure ℝ := volume.restrict Kt
    let μX : Measure (Phase d) := volume.restrict Kx
    letI instCauchyForceEnergyTimeProductLocallyMemLpFiniteTime : IsFiniteMeasure μT :=
      ⟨by simpa [μT] using hKt.measure_lt_top⟩
    letI instCauchyForceEnergyTimeProductLocallyMemLpFinitePhase : IsFiniteMeasure μX :=
      ⟨by simpa [μX] using hKx.measure_lt_top⟩
    have hbAEM : AEStronglyMeasurable b μT :=
      hb.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hbLp : MemLp b ∞ μT :=
      memLp_top_of_bound hbAEM B (ae_restrict_of_forall_mem hKt.measurableSet hB)
    have hbLift : MemLp (fun z : ℝ × Phase d => b z.1) ∞ (μT.prod μX) :=
      hbLp.comp_fst μX
    have hfLift : MemLp (fun z : ℝ × Phase d => f z.2) 2 (μT.prod μX) :=
      hfK.comp_snd μT
    have hProd : MemLp (fun z : ℝ × Phase d => b z.1 • f z.2) 2 (μT.prod μX) :=
      MemLp.smul hbLift hfLift
    have hMeasure : μT.prod μX = volume.restrict (Kt ×ˢ Kx) := by
      dsimp [μT, μX]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    have hRect : MemLp (fun z : ℝ × Phase d => b z.1 • f z.2) 2
        (volume.restrict (Kt ×ˢ Kx)) := by
      rw [← hMeasure]
      exact hProd
    exact hRect.mono_measure (Measure.restrict_mono_set (μ := volume) hSK)
  · intro hg K hK hKD
    obtain ⟨I, hI, hImeas, hIvol, hIvolTop, hInonzero⟩ :=
      forceEnergyExistsTimeInterval b hb hbne
    let μT : Measure ℝ := volume.restrict I
    let μX : Measure (Phase d) := volume.restrict K
    letI instCauchyForceEnergyTimeProductLocallyMemLpReverseFiniteTime : IsFiniteMeasure μT :=
      ⟨by simpa [μT] using hI.measure_lt_top⟩
    letI instCauchyForceEnergyTimeProductLocallyMemLpReverseFinitePhase : IsFiniteMeasure μX :=
      ⟨by simpa [μX] using hK.measure_lt_top⟩
    have hIK : IsCompact (I ×ˢ K) := hI.prod hK
    have hIKD : I ×ˢ K ⊆ univ ×ˢ D := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨mem_univ t, hKD hx⟩
    have hWeighted : MemLp (fun z : ℝ × Phase d => b z.1 • f z.2) 2
        (volume.restrict (I ×ˢ K)) := hg (I ×ˢ K) hIK hIKD
    have hMeasure : μT.prod μX = volume.restrict (I ×ˢ K) := by
      dsimp [μT, μX]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    have hWeightedProd : MemLp (fun z : ℝ × Phase d => b z.1 • f z.2) 2
        (μT.prod μX) := by
      rw [hMeasure]
      exact hWeighted
    have hbI : ContinuousOn b I :=
      (continuousOn_univ.mpr hb).mono (subset_univ I)
    have hInvCont : ContinuousOn (fun t : ℝ => (b t)⁻¹) I :=
      hbI.inv₀ (fun t ht => hInonzero t ht)
    obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hInvCont
    have hInvAEM : AEStronglyMeasurable (fun t : ℝ => (b t)⁻¹) μT := by
      exact (hb.measurable.inv).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hInvLp : MemLp (fun t : ℝ => (b t)⁻¹) ∞ μT :=
      memLp_top_of_bound hInvAEM B (ae_restrict_of_forall_mem hImeas hB)
    have hInvLift : MemLp (fun z : ℝ × Phase d => (b z.1)⁻¹) ∞ (μT.prod μX) :=
      hInvLp.comp_fst μX
    have hFactorized : MemLp
        (fun z : ℝ × Phase d => (b z.1)⁻¹ • (b z.1 • f z.2)) 2 (μT.prod μX) :=
      MemLp.smul hInvLift hWeightedProd
    have hEq :
        (fun z : ℝ × Phase d => (b z.1)⁻¹ • (b z.1 • f z.2)) =ᵐ[μT.prod μX]
          (fun z => f z.2) := by
      rw [hMeasure]
      apply ae_restrict_of_forall_mem (s := I ×ˢ K)
        (hI.measurableSet.prod hK.measurableSet)
      intro z hz
      rcases Set.mem_prod.mp hz with ⟨ht, _⟩
      simp [smul_smul, inv_mul_cancel₀ (hInonzero z.1 ht)]
    have hLiftAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => f z.2) (μT.prod μX) :=
      (aestronglyMeasurable_congr hEq).1 hFactorized.aestronglyMeasurable
    have hLift : MemLp (fun z : ℝ × Phase d => f z.2) 2 (μT.prod μX) := by
      apply hFactorized.congr_norm hLiftAEM
      filter_upwards [hEq] with z hz
      rw [hz]
    have hTimePos : 0 < μT Set.univ := by
      simpa [μT] using hIvol
    have hTimeNe : μT ≠ 0 := by
      intro hzero
      have hz := congrArg (fun ν : Measure ℝ => ν Set.univ) hzero
      exact (ne_of_gt hTimePos) hz
    letI instCauchyForceEnergyTimeProductLocallyMemLpReverseAEneBot : (ae μT).NeBot :=
      ae_neBot.mpr hTimeNe
    have hfAEM : AEStronglyMeasurable f μX := hLiftAEM.of_comp_snd hTimeNe
    have hSq : Integrable (fun z : ℝ × Phase d => ‖f z.2‖ ^ 2) (μT.prod μX) :=
      (memLp_two_iff_integrable_sq_norm hLiftAEM).mp hLift
    have hSlices := hSq.prod_right_ae
    have hTimeMem : ∀ᵐ t ∂μT, t ∈ I := ae_restrict_mem hImeas
    obtain ⟨t, ht⟩ := (hTimeMem.and hSlices).exists
    have hfSq : Integrable (fun x : Phase d => ‖f x‖ ^ 2) μX := by
      simpa using ht.2
    exact (memLp_two_iff_integrable_sq_norm hfAEM).2 hfSq

end GKEK.Internal.Cauchy
