/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Thermal pullback Lebesgue norm
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private def affinePosHomeomorph {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : GKEK.Pos d) : GKEK.Pos d ≃ₜ GKEK.Pos d :=
  Homeomorph.mk
    { toFun := fun x => b + a • x
      invFun := fun x => a⁻¹ • (x - b)
      left_inv := by
        intro x
        simp [smul_smul, ha]
      right_inv := by
        intro x
        simp [smul_smul, ha] }

private def affinePosScale (d : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(a ^ d)⁻¹|

private theorem affinePos_map {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : GKEK.Pos d) :
    Measure.map (affinePosHomeomorph a ha b) volume =
      affinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
  have hscale : Measure.map (fun x : GKEK.Pos d => a • x) volume =
      affinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
    rw [Measure.map_addHaar_smul (μ := volume) ha]
    congr 1
    simp [affinePosScale, GKEK.Pos]
  change Measure.map (fun x : GKEK.Pos d => b + a • x) volume = _
  calc
    Measure.map (fun x : GKEK.Pos d => b + a • x) volume =
        Measure.map (fun x : GKEK.Pos d => b + x)
          (Measure.map (fun x : GKEK.Pos d => a • x) volume) := by
            rw [show (fun x : GKEK.Pos d => b + a • x) =
              (fun x => b + x) ∘ (fun x : GKEK.Pos d => a • x) by rfl]
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map (fun x : GKEK.Pos d => b + x)
          (affinePosScale d a • (volume : Measure (GKEK.Pos d))) := by rw [hscale]
    _ = affinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
          rw [Measure.map_smul _ (by fun_prop),
            (measurePreserving_add_left volume b).map_eq]

private def thermalPhaseHomeomorph {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (τ : ℝ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d := by
  let aq : ℝ := σ * ε ^ 2
  have haq : aq ≠ 0 := by
    dsimp [aq]
    rcases hσ with hσ | hσ <;> simp [hσ, hε.ne']
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  exact (e.trans
    ((Homeomorph.prodCongr
      (affinePosHomeomorph aq haq (x₀.q + (σ * ε * τ) • x₀.p))
      (affinePosHomeomorph ε hε.ne' x₀.p)).trans e.symm))

private theorem thermalPhase_map {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (τ : ℝ) :
    Measure.map (thermalPhaseHomeomorph x₀ σ ε hσ hε τ) volume =
      (affinePosScale d (σ * ε ^ 2) * affinePosScale d ε) •
        (volume : Measure (GKEK.Phase d)) := by
  let aq : ℝ := σ * ε ^ 2
  have haq : aq ≠ 0 := by
    dsimp [aq]
    rcases hσ with hσ | hσ <;> simp [hσ, hε.ne']
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let fq := affinePosHomeomorph aq haq (x₀.q + (σ * ε * τ) • x₀.p)
  let fp := affinePosHomeomorph ε hε.ne' x₀.p
  have hq := affinePos_map aq haq (x₀.q + (σ * ε * τ) • x₀.p)
  have hp := affinePos_map ε hε.ne' x₀.p
  have he : Measure.map e volume =
      (volume.prod volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    change Measure.map (WithLp.ofLp) volume = _
    simpa only [Measure.volume_eq_prod] using
      (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)).map_eq
  have hesym : Measure.map e.symm
      (volume.prod volume : Measure (GKEK.Pos d × GKEK.Pos d)) =
        (volume : Measure (GKEK.Phase d)) := by
    change Measure.map (WithLp.toLp 2) (volume.prod volume) = _
    simpa only [Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)).map_eq
  calc
    Measure.map (thermalPhaseHomeomorph x₀ σ ε hσ hε τ) volume =
        Measure.map e.symm
          (Measure.map (Homeomorph.prodCongr fq fp) (Measure.map e volume)) := by
            change Measure.map (e.symm ∘ (Homeomorph.prodCongr fq fp) ∘ e) volume = _
            rw [← Measure.map_map (by fun_prop) (by fun_prop)]
            rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
          (Measure.map (Homeomorph.prodCongr fq fp) (volume.prod volume)) := by rw [he]
    _ = Measure.map e.symm
          ((Measure.map fq volume).prod (Measure.map fp volume)) := by
            congr 1
            change Measure.map (Prod.map fq fp) (volume.prod volume) = _
            rw [← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
          ((affinePosScale d aq • (volume : Measure (GKEK.Pos d))).prod
            (affinePosScale d ε • (volume : Measure (GKEK.Pos d)))) := by
            rw [hq, hp]
    _ = Measure.map e.symm
          ((affinePosScale d aq * affinePosScale d ε) • (volume.prod volume)) := by
            rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    _ = (affinePosScale d aq * affinePosScale d ε) •
          (volume : Measure (GKEK.Phase d)) := by
            rw [Measure.map_smul _ (by fun_prop), hesym]

private theorem thermalPhaseScale_eq {d : ℕ} (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) :
    affinePosScale d (σ * ε ^ 2) * affinePosScale d ε =
      ENNReal.ofReal ((ε ^ (3 * (d : ℝ)))⁻¹) := by
  rw [affinePosScale, affinePosScale,
    ← ENNReal.ofReal_mul (abs_nonneg (((σ * ε ^ 2) ^ d)⁻¹))]
  congr 1
  rcases hσ with hσ | hσ
  · subst σ
    simp only [one_mul]
    have he : 3 * (d : ℝ) = (3 * d : ℕ) := by simp
    rw [he, Real.rpow_natCast]
    simp [abs_of_pos hε, pow_mul]
    ring
  · subst σ
    have he : 3 * (d : ℝ) = (3 * d : ℕ) := by simp
    rw [he, Real.rpow_natCast]
    simp [abs_of_pos hε, pow_mul]
    ring

private theorem thermalPhaseHomeomorph_apply {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (τ : ℝ) (x : GKEK.Phase d) :
    thermalPhaseHomeomorph x₀ σ ε hσ hε τ x =
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le (τ, x)).2 := by
  apply (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).injective
  change Prod.map
      (fun y => x₀.q + (σ * ε * τ) • x₀.p + (σ * ε ^ 2) • y)
      (fun ν => x₀.p + ε • ν)
      ((WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)) x) =
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d))
      ((GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le (τ, x)).2)
  apply Prod.ext
  · simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.homeomorphProd,
      WithLp.equiv_apply, WithLp.ofLp_fst]
  · simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.homeomorphProd,
      WithLp.equiv_apply, WithLp.ofLp_snd]

/-- **Equation (eq:thermal-norm).** The thermal pullback of a nonnegative phase function obeys the
Lebesgue norm bound, proved. -/
theorem thermal_norm {d : ℕ} (x₀ : GKEK.Phase d) (σ ε ℓ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1) (hℓ : 0 < ℓ)
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (hQ_bounded : Bornology.IsBounded Q)
    (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (Ephase : Set (GKEK.Phase d))
    (hprojection : ∀ z ∈ Q,
      (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2 ∈ Ephase)
    (φ : GKEK.Phase d → ℝ≥0∞)
    (hφ : AEMeasurable φ (volume.restrict Ephase)) :
    ∫⁻ z, φ (GKEK.Internal.Wells.thermalRescaling
      x₀ σ ε hσ hε hε_le z).2 ∂(volume.restrict Q) ≤
      ENNReal.ofReal (ℓ / ε ^ (3 * d)) *
        ∫⁻ x, φ x ∂(volume.restrict Ephase) := by
  -- Keep the source's bounded-domain premise in the public interface.
  have _hQ_bounded_source := hQ_bounded
  let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun z =>
    (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le z).2
  have hF_eq : F = fun z => GKEK.Phase.mk
      (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q)
      (x₀.p + ε • z.2.p) := by
    funext z
    rfl
  have hF : Measurable F := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).1)
      fun_prop
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) z.2).2)
      fun_prop
    have hcont : Continuous F := by
      rw [hF_eq]
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
        (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q,
          x₀.p + ε • z.2.p))
      fun_prop
    exact hcont.measurable
  let μ : Measure (GKEK.Phase d) := Measure.map F (volume.restrict Q)
  let c : ℝ≥0∞ := ENNReal.ofReal (ℓ / ε ^ (3 * d))
  have hpow : ε ^ (3 * (d : ℝ)) = ε ^ (3 * d : ℕ) := by
    rw [show 3 * (d : ℝ) = ((3 * d : ℕ) : ℝ) by norm_num]
    exact Real.rpow_natCast ε (3 * d)
  have hcphase : affinePosScale d (σ * ε ^ 2) * affinePosScale d ε =
      ENNReal.ofReal ((ε ^ (3 * (d : ℝ)))⁻¹) :=
    thermalPhaseScale_eq σ ε hσ hε
  have hc : affinePosScale d (σ * ε ^ 2) * affinePosScale d ε * ENNReal.ofReal ℓ = c := by
    dsimp [c]
    rw [hcphase]
    rw [hpow]
    have hpower : 0 < ε ^ (3 * d : ℕ) := pow_pos hε _
    calc
      ENNReal.ofReal ((ε ^ (3 * d : ℕ))⁻¹) * ENNReal.ofReal ℓ =
          ENNReal.ofReal ((ε ^ (3 * d : ℕ))⁻¹ * ℓ) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpower.le)]
      _ = ENNReal.ofReal (ℓ / ε ^ (3 * d : ℕ)) := by
            congr 1
            field_simp
  have hμ_le : μ ≤ c • (volume.restrict Ephase) := by
    rw [Measure.le_iff]
    intro s hs
    let A : Set (ℝ × GKEK.Phase d) := Q ∩ F ⁻¹' s
    have hA : MeasurableSet A := by
      exact hQ_open.measurableSet.inter (hs.preimage hF)
    have htime_open : IsOpen (Prod.fst '' Q) := by
      exact isOpenMap_fst _ hQ_open
    have htime : MeasurableSet (Prod.fst '' Q) := htime_open.measurableSet
    have hsection (τ : ℝ) :
        volume (Prod.mk τ ⁻¹' A) ≤
          (Prod.fst '' Q).indicator
            (fun _ => affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
              volume (Ephase ∩ s)) τ := by
      by_cases hτ : τ ∈ Prod.fst '' Q
      · rw [Set.indicator_of_mem hτ]
        let H := thermalPhaseHomeomorph x₀ σ ε hσ hε τ
        have hsubset : Prod.mk τ ⁻¹' A ⊆ H ⁻¹' (Ephase ∩ s) := by
          intro x hx
          change (τ, x) ∈ A at hx
          change (τ, x) ∈ Q ∧ F (τ, x) ∈ s at hx
          rcases hx with ⟨hxQ, hxs⟩
          change H x ∈ Ephase ∩ s
          have happly : H x = F (τ, x) := by
            dsimp [H, F]
            exact (thermalPhaseHomeomorph_apply x₀ σ ε hσ hε hε_le τ x).symm
          constructor
          · rw [happly]
            exact hprojection (τ, x) hxQ
          · rw [happly]
            exact hxs
        calc
          volume (Prod.mk τ ⁻¹' A) ≤ volume (H ⁻¹' (Ephase ∩ s)) := measure_mono hsubset
          _ = affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
                volume (Ephase ∩ s) := by
              calc
                volume (H ⁻¹' (Ephase ∩ s)) =
                    Measure.map H.toMeasurableEquiv volume (Ephase ∩ s) := by
                      simpa using (H.toMeasurableEquiv.map_apply
                        (μ := volume) (Ephase ∩ s)).symm
                _ = (affinePosScale d (σ * ε ^ 2) * affinePosScale d ε) *
                    volume (Ephase ∩ s) := by
                      have hmap : Measure.map H.toMeasurableEquiv volume =
                          (affinePosScale d (σ * ε ^ 2) * affinePosScale d ε) • volume := by
                        change Measure.map (thermalPhaseHomeomorph x₀ σ ε hσ hε τ) volume = _
                        exact thermalPhase_map x₀ σ ε hσ hε τ
                      rw [hmap, smul_apply, smul_eq_mul]
      · have hempty : Prod.mk τ ⁻¹' A = ∅ := by
          ext x
          constructor
          · intro hx
            change (τ, x) ∈ A at hx
            change (τ, x) ∈ Q ∧ F (τ, x) ∈ s at hx
            exact (hτ ⟨(τ, x), hx.1, rfl⟩).elim
          · simp
        simp [hτ, hempty]
    calc
      μ s = ∫⁻ τ, volume (Prod.mk τ ⁻¹' A) ∂volume := by
        rw [Measure.map_apply hF hs, Measure.restrict_apply (hs.preimage hF), inter_comm]
        rw [Measure.volume_eq_prod, Measure.prod_apply hA]
      _ ≤ ∫⁻ τ, (Prod.fst '' Q).indicator
            (fun _ => affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
              volume (Ephase ∩ s)) τ ∂volume := by
            exact lintegral_mono hsection
      _ = (affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
            volume (Ephase ∩ s)) * volume (Prod.fst '' Q) := by
            rw [lintegral_indicator_const htime]
      _ ≤ (affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
            volume (Ephase ∩ s)) * ENNReal.ofReal ℓ := by
              gcongr
      _ = (c • volume.restrict Ephase) s := by
            rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
            calc
              affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
                  volume (Ephase ∩ s) * ENNReal.ofReal ℓ =
                    (affinePosScale d (σ * ε ^ 2) * affinePosScale d ε *
                      ENNReal.ofReal ℓ) * volume (Ephase ∩ s) := by ac_rfl
              _ = c * volume (Ephase ∩ s) := by rw [hc]
              _ = c * volume (s ∩ Ephase) := by rw [inter_comm]
  have hμ_ac : μ ≪ volume.restrict Ephase :=
    Measure.absolutelyContinuous_of_le_smul hμ_le
  have hφμ : AEMeasurable φ μ := hφ.mono_ac hμ_ac
  have hresult :
      ∫⁻ z, φ (F z) ∂(volume.restrict Q) ≤
        c * ∫⁻ x, φ x ∂(volume.restrict Ephase) := calc
    ∫⁻ z, φ (F z) ∂(volume.restrict Q) = ∫⁻ x, φ x ∂μ := by
      exact (lintegral_map' hφμ hF.aemeasurable).symm
    _ ≤ c * ∫⁻ x, φ x ∂(volume.restrict Ephase) := by
      calc
        ∫⁻ x, φ x ∂μ ≤ ∫⁻ x, φ x ∂(c • volume.restrict Ephase) :=
          lintegral_mono' hμ_le le_rfl
        _ = c * ∫⁻ x, φ x ∂(volume.restrict Ephase) := by
          rw [lintegral_smul_measure, smul_eq_mul]
  simpa [F, c, Nat.cast_mul] using hresult

end GKEK.Internal.Wells

end
