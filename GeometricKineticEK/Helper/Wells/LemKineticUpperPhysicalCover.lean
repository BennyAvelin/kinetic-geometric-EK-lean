/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Transfer the kinetic upper bound to physical phase space
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private def kineticUpperAffinePosHomeomorph {d : ℕ} (a : ℝ) (ha : a ≠ 0)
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

private def kineticUpperAffinePosScale (d : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(a ^ d)⁻¹|

private theorem kineticUpperAffinePosMap {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (b : GKEK.Pos d) :
    Measure.map (kineticUpperAffinePosHomeomorph a ha b) volume =
      kineticUpperAffinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
  have hscale : Measure.map (fun x : GKEK.Pos d => a • x) volume =
      kineticUpperAffinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
    rw [Measure.map_addHaar_smul (μ := volume) ha]
    congr 1
    simp [kineticUpperAffinePosScale, GKEK.Pos]
  change Measure.map (fun x : GKEK.Pos d => b + a • x) volume = _
  calc
    Measure.map (fun x : GKEK.Pos d => b + a • x) volume =
        Measure.map (fun x : GKEK.Pos d => b + x)
          (Measure.map (fun x : GKEK.Pos d => a • x) volume) := by
            rw [show (fun x : GKEK.Pos d => b + a • x) =
              (fun x => b + x) ∘ (fun x : GKEK.Pos d => a • x) by rfl]
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map (fun x : GKEK.Pos d => b + x)
          (kineticUpperAffinePosScale d a • (volume : Measure (GKEK.Pos d))) := by
            rw [hscale]
    _ = kineticUpperAffinePosScale d a • (volume : Measure (GKEK.Pos d)) := by
          rw [Measure.map_smul _ (by fun_prop),
            (measurePreserving_add_left volume b).map_eq]

private def kineticUpperThermalPhaseHomeomorph {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (τ : ℝ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d := by
  let aq : ℝ := σ * ε ^ 2
  have haq : aq ≠ 0 := by
    dsimp [aq]
    rcases hσ with hσ | hσ <;> simp [hσ, hε.ne']
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  exact e.trans
    ((Homeomorph.prodCongr
      (kineticUpperAffinePosHomeomorph aq haq (x₀.q + (σ * ε * τ) • x₀.p))
      (kineticUpperAffinePosHomeomorph ε hε.ne' x₀.p)).trans e.symm)

private theorem kineticUpperThermalPhaseMap {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (τ : ℝ) :
    Measure.map (kineticUpperThermalPhaseHomeomorph x₀ σ ε hσ hε τ) volume =
      (kineticUpperAffinePosScale d (σ * ε ^ 2) *
        kineticUpperAffinePosScale d ε) • (volume : Measure (GKEK.Phase d)) := by
  let aq : ℝ := σ * ε ^ 2
  have haq : aq ≠ 0 := by
    dsimp [aq]
    rcases hσ with hσ | hσ <;> simp [hσ, hε.ne']
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let fq := kineticUpperAffinePosHomeomorph aq haq (x₀.q + (σ * ε * τ) • x₀.p)
  let fp := kineticUpperAffinePosHomeomorph ε hε.ne' x₀.p
  have hq := kineticUpperAffinePosMap aq haq (x₀.q + (σ * ε * τ) • x₀.p)
  have hp := kineticUpperAffinePosMap ε hε.ne' x₀.p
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
    Measure.map (kineticUpperThermalPhaseHomeomorph x₀ σ ε hσ hε τ) volume =
        Measure.map e.symm
          (Measure.map (Homeomorph.prodCongr fq fp) (Measure.map e volume)) := by
            change Measure.map (e.symm ∘ (Homeomorph.prodCongr fq fp) ∘ e) volume = _
            rw [← Measure.map_map (by fun_prop) (by fun_prop)]
            rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
          (Measure.map (Homeomorph.prodCongr fq fp) (volume.prod volume)) := by rw [he]
    _ = Measure.map e.symm ((Measure.map fq volume).prod (Measure.map fp volume)) := by
          congr 1
          change Measure.map (Prod.map fq fp) (volume.prod volume) = _
          rw [← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
          ((kineticUpperAffinePosScale d aq • (volume : Measure (GKEK.Pos d))).prod
            (kineticUpperAffinePosScale d ε • (volume : Measure (GKEK.Pos d)))) := by
          rw [hq, hp]
    _ = Measure.map e.symm
          ((kineticUpperAffinePosScale d aq * kineticUpperAffinePosScale d ε) •
            (volume.prod volume)) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    _ = (kineticUpperAffinePosScale d aq * kineticUpperAffinePosScale d ε) •
          (volume : Measure (GKEK.Phase d)) := by
          rw [Measure.map_smul _ (by fun_prop), hesym]

private theorem kineticUpperThermalPhase_apply {d : ℕ} (x₀ : GKEK.Phase d)
    (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hεle : ε ≤ 1)
    (τ : ℝ) (x : GKEK.Phase d) :
    kineticUpperThermalPhaseHomeomorph x₀ σ ε hσ hε τ x =
      (thermalRescaling x₀ σ ε hσ hε hεle (τ, x)).2 := by
  apply (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).injective
  change Prod.map
      (fun y => x₀.q + (σ * ε * τ) • x₀.p + (σ * ε ^ 2) • y)
      (fun ν => x₀.p + ε • ν)
      ((WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)) x) =
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d))
      ((thermalRescaling x₀ σ ε hσ hε hεle (τ, x)).2)
  apply Prod.ext
  · simp [thermalRescaling, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.homeomorphProd, WithLp.equiv_apply, WithLp.ofLp_fst]
  · simp [thermalRescaling, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.homeomorphProd, WithLp.equiv_apply, WithLp.ofLp_snd]

private theorem kineticUpperThermalPhaseSymmQuasiMeasurePreserving {d : ℕ}
    (x₀ : GKEK.Phase d) (ε : ℝ) (hε : 0 < ε) (τ : ℝ) :
    QuasiMeasurePreserving
      (kineticUpperThermalPhaseHomeomorph x₀ 1 ε (Or.inl rfl) hε τ).symm volume volume := by
  let H := kineticUpperThermalPhaseHomeomorph x₀ 1 ε (Or.inl rfl) hε τ
  let c := kineticUpperAffinePosScale d (1 * ε ^ 2) * kineticUpperAffinePosScale d ε
  have hscalePos (a : ℝ) (ha : a ≠ 0) : 0 < kineticUpperAffinePosScale d a := by
    rw [kineticUpperAffinePosScale, ENNReal.ofReal_pos]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ha))
  have hcpos : 0 < c := ENNReal.mul_pos
    (hscalePos (1 * ε ^ 2) (mul_ne_zero one_ne_zero (pow_ne_zero 2 hε.ne'))).ne'
    (hscalePos ε hε.ne').ne'
  have hc : c ≠ 0 := hcpos.ne'
  have hmap : Measure.map H volume = c • (volume : Measure (GKEK.Phase d)) := by
    simpa [H, c] using kineticUpperThermalPhaseMap x₀ 1 ε (Or.inl rfl) hε τ
  have hcomp : Measure.map H.symm (Measure.map H volume) = volume := by
    rw [Measure.map_map H.symm.measurable H.measurable]
    simp [H]
  have hrel : (volume : Measure (GKEK.Phase d)) = c • Measure.map H.symm volume := by
    calc
      volume = Measure.map H.symm (Measure.map H volume) := hcomp.symm
      _ = Measure.map H.symm (c • (volume : Measure (GKEK.Phase d))) := by rw [hmap]
      _ = c • Measure.map H.symm volume := by rw [Measure.map_smul _ (by fun_prop)]
  refine ⟨H.symm.measurable.aemeasurable, ?_⟩
  intro s hs
  have hval : volume s = c * Measure.map H.symm volume s := by
    simpa [smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure (GKEK.Phase d) => μ s) hrel
  rw [hs] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hc

private theorem kineticUpperHalfCylinderOpen {d : ℕ} :
    IsOpen (kineticUpperCylinder (d := d) (1 / 2)) := by
  change IsOpen {z : ℝ × GKEK.Phase d |
    1 / 8 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
      ‖z.2.q‖ < (1 / 2 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 / 2}
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    fun_prop [GKEK.Phase.p]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem kineticUpperPatchOpen {d : ℕ} (ε : ℝ)
    (V : GKEK.Phase d → Set (GKEK.Phase d))
    (hV : ∀ x₀, V x₀ = Set.image
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2)))
    (x₀ : GKEK.Phase d) : IsOpen (V x₀) := by
  rw [hV x₀]
  let e := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have heq : (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) = e.symm := by
    funext y
    apply e.injective
    simp [e, GKEK.Phase.mk, WithLp.homeomorphProd, WithLp.equiv_apply]
  rw [heq]
  exact e.symm.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball)

private theorem kineticUpperPatchCenterMem {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (V : GKEK.Phase d → Set (GKEK.Phase d))
    (hV : ∀ x₀, V x₀ = Set.image
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2)))
    (x₀ : GKEK.Phase d) : x₀ ∈ V x₀ := by
  rw [hV x₀]
  change ∃ y ∈ Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2),
    GKEK.Phase.mk y.1 y.2 = x₀
  refine ⟨(x₀.q, x₀.p), ?_, ?_⟩
  · exact ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
  · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    change (x₀.ofLp.1, x₀.ofLp.2) = x₀.ofLp
    exact Prod.mk.eta

private theorem kineticUpperPatchSubsetThermalImage {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (x₀ : GKEK.Phase d) (τ : ℝ)
    (hτsmall : |ε * τ| < ε ^ 2 / (16 * (‖x₀.p‖ + 1)))
    (V : GKEK.Phase d → Set (GKEK.Phase d))
    (hV : ∀ x₀, V x₀ = Set.image
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2))) :
    V x₀ ⊆ kineticUpperThermalPhaseHomeomorph x₀ 1 ε (Or.inl rfl) hε τ ''
      {y : GKEK.Phase d | ‖y.q‖ < 1 / 8 ∧ ‖y.p‖ < 1 / 2} := by
  intro x hx
  rw [hV x₀] at hx
  simp only [mem_image] at hx
  rcases hx with ⟨⟨q, p⟩, ⟨hqball, hpball⟩, rfl⟩
  have hqdist : ‖q - x₀.q‖ < ε ^ 2 / 16 := by
    simpa [dist_eq_norm] using hqball
  have hpdist : ‖p - x₀.p‖ < ε / 2 := by
    simpa [dist_eq_norm] using hpball
  have hshift : ‖(ε * τ) • x₀.p‖ < ε ^ 2 / 16 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hpden : 0 < 16 * (‖x₀.p‖ + 1) := by positivity
    have hnormp : 0 ≤ ‖x₀.p‖ := norm_nonneg _
    have hmul : |ε * τ| * ‖x₀.p‖ ≤
        (ε ^ 2 / (16 * (‖x₀.p‖ + 1))) * ‖x₀.p‖ := by
      exact mul_le_mul_of_nonneg_right (le_of_lt hτsmall) hnormp
    have hfrac : (ε ^ 2 / (16 * (‖x₀.p‖ + 1))) * ‖x₀.p‖ < ε ^ 2 / 16 := by
      have hden : 0 < 16 * (‖x₀.p‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [sq_nonneg ε, hnormp]
    exact hmul.trans_lt hfrac
  have hqsum : ‖q - (x₀.q + (ε * τ) • x₀.p)‖ < ε ^ 2 / 8 := by
    have htriangle : ‖q - (x₀.q + (ε * τ) • x₀.p)‖ ≤
        ‖q - x₀.q‖ + ‖(ε * τ) • x₀.p‖ := by
      convert norm_sub_le (q - x₀.q) ((ε * τ) • x₀.p) using 1
      abel
    linarith
  let y := GKEK.Phase.mk ((ε ^ 2)⁻¹ • (q - (x₀.q + (ε * τ) • x₀.p)))
    (ε⁻¹ • (p - x₀.p))
  have hyq : ‖y.q‖ < 1 / 8 := by
    change ‖(ε ^ 2)⁻¹ • (q - (x₀.q + (ε * τ) • x₀.p))‖ < 1 / 8
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hε))]
    calc
      (ε ^ 2)⁻¹ * ‖q - (x₀.q + (ε * τ) • x₀.p)‖ <
          (ε ^ 2)⁻¹ * (ε ^ 2 / 8) :=
        mul_lt_mul_of_pos_left hqsum (inv_pos.mpr (sq_pos_of_pos hε))
      _ = 1 / 8 := by field_simp
  have hyp : ‖y.p‖ < 1 / 2 := by
    change ‖ε⁻¹ • (p - x₀.p)‖ < 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc
      ε⁻¹ * ‖p - x₀.p‖ < ε⁻¹ * (ε / 2) := mul_lt_mul_of_pos_left hpdist (inv_pos.mpr hε)
      _ = 1 / 2 := by field_simp
  refine ⟨y, ⟨hyq, hyp⟩, ?_⟩
  apply (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).injective
  apply Prod.ext
  · conv_lhs =>
      simp [y, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      kineticUpperThermalPhaseHomeomorph, kineticUpperAffinePosHomeomorph,
        WithLp.homeomorphProd, WithLp.equiv_apply, WithLp.ofLp_fst]
    have heps2 : ε ^ 2 * (ε ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 2 hε.ne')
    rw [smul_smul, heps2, one_smul]
    abel
  · conv_lhs =>
      simp [y, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      kineticUpperThermalPhaseHomeomorph, kineticUpperAffinePosHomeomorph,
        WithLp.homeomorphProd, WithLp.equiv_apply, WithLp.ofLp_snd]
    have heps : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    rw [smul_smul, heps, one_smul]
    abel

private theorem kineticUpperPatchAEMeasurableBound {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hεle : ε ≤ 1) (x₀ : GKEK.Phase d) (w : GKEK.Phase d → ℝ) (C : ℝ)
    (V : GKEK.Phase d → Set (GKEK.Phase d))
    (hV : ∀ x₀, V x₀ = Set.image
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2)))
    (hlocal : ∀ᵐ z ∂(volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2))),
        w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle z).2 ≤ C) :
    ∀ᵐ x ∂(volume.restrict (V x₀)), w x ≤ C := by
  let Q := kineticUpperCylinder (d := d) (1 / 2)
  let S : Set (GKEK.Phase d) := {y | ‖y.q‖ < 1 / 8 ∧ ‖y.p‖ < 1 / 2}
  have hQopen : IsOpen Q := by simpa [Q] using kineticUpperHalfCylinderOpen
  have hglobal : ∀ᵐ z ∂volume, z ∈ Q →
      w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle z).2 ≤ C :=
    (ae_restrict_iff' hQopen.measurableSet).1 hlocal
  have hprod : ∀ᵐ z : ℝ × GKEK.Phase d ∂(volume.prod volume),
      z ∈ Q → w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle z).2 ≤ C := by
    rw [← Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact hglobal
  have htime : ∀ᵐ τ ∂volume, ∀ᵐ y ∂volume,
      (τ, y) ∈ Q → w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle (τ, y)).2 ≤ C := by
    exact Measure.ae_ae_of_ae_prod hprod
  let δ := min (1 / 8 : ℝ) (ε / (16 * (‖x₀.p‖ + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hIvol : volume (Ioo (-δ) δ) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have htimeI : ∀ᵐ τ ∂(volume.restrict (Ioo (-δ) δ)),
      ∀ᵐ y ∂volume, (τ, y) ∈ Q →
        w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle (τ, y)).2 ≤ C :=
    ae_restrict_of_ae htime
  obtain ⟨τ, hτI, hτgood⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIvol htimeI
  have hτabs : |τ| < δ := by simpa [abs_lt] using hτI
  have hτcyl : 1 / 8 - (1 / 2 : ℝ) ^ 2 < τ ∧ τ < 1 / 8 := by
    have hδleft : δ ≤ (1 / 8 : ℝ) := min_le_left _ _
    have hτabs' : |τ| < 1 / 8 := lt_of_lt_of_le hτabs hδleft
    have hτ' := abs_lt.mp hτabs'
    constructor
    · norm_num
      exact hτ'.1
    · exact hτ'.2
  have hτsmall : |ε * τ| < ε ^ 2 / (16 * (‖x₀.p‖ + 1)) := by
    have hτbound : |τ| < ε / (16 * (‖x₀.p‖ + 1)) := by
      exact lt_of_lt_of_le hτabs (min_le_right _ _)
    rw [abs_mul, abs_of_pos hε]
    calc
      ε * |τ| < ε * (ε / (16 * (‖x₀.p‖ + 1))) := mul_lt_mul_of_pos_left hτbound hε
      _ = ε ^ 2 / (16 * (‖x₀.p‖ + 1)) := by ring
  have hSopen : IsOpen S := by
    change IsOpen {y : GKEK.Phase d | ‖y.q‖ < 1 / 8 ∧ ‖y.p‖ < 1 / 2}
    have hq : Continuous (fun y : GKEK.Phase d => ‖y.q‖) := by fun_prop [GKEK.Phase.q]
    have hp : Continuous (fun y : GKEK.Phase d => ‖y.p‖) := by fun_prop [GKEK.Phase.p]
    exact (isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)
  have hsection : ∀ᵐ y ∂(volume.restrict S),
      w (kineticUpperThermalPhaseHomeomorph x₀ 1 ε (Or.inl rfl) hε τ y) ≤ C := by
    apply (ae_restrict_iff' hSopen.measurableSet).2
    filter_upwards [hτgood] with y hy hyS
    have hyQ : (τ, y) ∈ Q := by
      change 1 / 8 - (1 / 2 : ℝ) ^ 2 < τ ∧ τ < 1 / 8 ∧
        ‖y.q‖ < (1 / 2 : ℝ) ^ 3 ∧ ‖y.p‖ < 1 / 2
      norm_num [S] at hyS ⊢
      have hτlower : -(1 / 8 : ℝ) < τ := by norm_num at hτcyl; exact hτcyl.1
      exact ⟨hτlower, hτcyl.2, hyS.1, hyS.2⟩
    rw [kineticUpperThermalPhase_apply x₀ 1 ε (Or.inl rfl) hε hεle τ y]
    exact hy hyQ
  have hsectionGlobal : ∀ᵐ y ∂volume,
      y ∈ S → w (kineticUpperThermalPhaseHomeomorph x₀ 1 ε (Or.inl rfl) hε τ y) ≤ C :=
    (ae_restrict_iff' hSopen.measurableSet).1 hsection
  let H := kineticUpperThermalPhaseHomeomorph x₀ 1 ε (Or.inl rfl) hε τ
  have houtput : ∀ᵐ x ∂volume, H.symm x ∈ S → w x ≤ C := by
    have hqmp := kineticUpperThermalPhaseSymmQuasiMeasurePreserving x₀ ε hε τ
    filter_upwards [hqmp.ae hsectionGlobal] with x hx
    simpa [H] using hx
  have himage : V x₀ ⊆ H '' S := by
    exact kineticUpperPatchSubsetThermalImage ε hε x₀ τ hτsmall V hV
  have houtputV : ∀ᵐ x ∂(volume.restrict (V x₀)), w x ≤ C := by
    filter_upwards [ae_restrict_of_ae houtput,
      ae_restrict_mem (kineticUpperPatchOpen ε V hV x₀).measurableSet] with x hx hxV
    have hximg := himage hxV
    simp only [mem_image] at hximg
    rcases hximg with ⟨y, hyS, hxy⟩
    have hsymm : H.symm x = y := by
      calc
        H.symm x = H.symm (H y) := by rw [hxy]
        _ = y := H.left_inv y
    have hxS : H.symm x ∈ S := by rw [hsymm]; exact hyS
    exact hx hxS
  exact houtputV

private theorem kineticUpperAEForallFinset {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (p : ι → α → Prop)
    (hp : ∀ i ∈ s, ∀ᵐ x ∂μ, p i x) :
    ∀ᵐ x ∂μ, ∀ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [] with x
      intro i hi
      simp at hi
  | @insert i s hnot ih =>
      have htail : ∀ j ∈ s, ∀ᵐ x ∂μ, p j x := by
        intro j hj
        exact hp j (Finset.mem_insert_of_mem hj)
      have htailAll : ∀ᵐ x ∂μ, ∀ j ∈ s, p j x := ih htail
      have hhead : ∀ᵐ x ∂μ, p i x := hp i (Finset.mem_insert_self i s)
      filter_upwards [hhead, htailAll] with x hxhead hxtail
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hxhead
      · exact hxtail j hjs

/-- **The physical cover step in the proof of Lemma (lem:kinetic-upper).** Transfers the cylinder
almost everywhere bound to physical phase space using the affine thermal map and a finite cover of
`closure D₀`. -/
theorem kinetic_upper_physical_cover {d : ℕ} (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (D₀ : Set (GKEK.Phase d)) (hD₀compact : IsCompact (closure D₀))
    (w : GKEK.Phase d → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (V : GKEK.Phase d → Set (GKEK.Phase d))
    (hV : ∀ x₀, V x₀ = Set.image
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      (Metric.ball x₀.q (ε ^ 2 / 16) ×ˢ Metric.ball x₀.p (ε / 2)))
    (hlocal : ∀ x₀ ∈ closure D₀, ∀ᵐ z ∂(volume.restrict
      (kineticUpperCylinder (d := d) (1 / 2))),
        w (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle z).2 ≤ C) :
    (∀ x₀ ∈ closure D₀, ∀ t : ℝ,
      |t| < min (ε / 8) (ε ^ 2 / (16 * (‖x₀.p‖ + 1))) →
        (V x₀ ⊆ {x | ∃ z : ℝ × GKEK.Phase d,
          z ∈ kineticUpperCylinder (d := d) (1 / 2) ∧
          (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle z).1 = t ∧
          (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle z).2 = x}) ∧
        (∀ᵐ x ∂(volume.restrict (V x₀)), w x ≤ C)) ∧
      (∀ᵐ x ∂(volume.restrict D₀), w x ≤ C) := by
  have _hC := hC
  constructor
  · intro x₀ hx₀ t ht
    constructor
    · intro x hxV
      have ht1 : |t| < ε / 8 := lt_of_lt_of_le ht (min_le_left _ _)
      have ht2 : |t| < ε ^ 2 / (16 * (‖x₀.p‖ + 1)) :=
        lt_of_lt_of_le ht (min_le_right _ _)
      rw [hV x₀] at hxV
      simp only [mem_image] at hxV
      rcases hxV with ⟨⟨q, p⟩, ⟨hqball, hpball⟩, hxeq⟩
      subst x
      have hqdist : ‖q - x₀.q‖ < ε ^ 2 / 16 := by
        simpa [dist_eq_norm] using hqball
      have hpdist : ‖p - x₀.p‖ < ε / 2 := by
        simpa [dist_eq_norm] using hpball
      have hshift : ‖t • x₀.p‖ < ε ^ 2 / 16 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hmul : |t| * ‖x₀.p‖ ≤
            (ε ^ 2 / (16 * (‖x₀.p‖ + 1))) * ‖x₀.p‖ := by
          exact mul_le_mul_of_nonneg_right (le_of_lt ht2) (norm_nonneg x₀.p)
        have hfrac : (ε ^ 2 / (16 * (‖x₀.p‖ + 1))) * ‖x₀.p‖ < ε ^ 2 / 16 := by
          have hpden : 0 < 16 * (‖x₀.p‖ + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpden]
          nlinarith [sq_nonneg ε, norm_nonneg x₀.p]
        exact hmul.trans_lt hfrac
      have hqsum : ‖q - (x₀.q + t • x₀.p)‖ < ε ^ 2 / 8 := by
        have htriangle : ‖q - (x₀.q + t • x₀.p)‖ ≤
            ‖q - x₀.q‖ + ‖t • x₀.p‖ := by
          convert norm_sub_le (q - x₀.q) (t • x₀.p) using 1
          abel
        linarith
      let y := GKEK.Phase.mk ((ε ^ 2)⁻¹ • (q - (x₀.q + t • x₀.p)))
        (ε⁻¹ • (p - x₀.p))
      have hyq : ‖y.q‖ < 1 / 8 := by
        change ‖(ε ^ 2)⁻¹ • (q - (x₀.q + t • x₀.p))‖ < 1 / 8
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hε))]
        calc
          (ε ^ 2)⁻¹ * ‖q - (x₀.q + t • x₀.p)‖ < (ε ^ 2)⁻¹ * (ε ^ 2 / 8) :=
            mul_lt_mul_of_pos_left hqsum (inv_pos.mpr (sq_pos_of_pos hε))
          _ = 1 / 8 := by field_simp
      have hyp : ‖y.p‖ < 1 / 2 := by
        change ‖ε⁻¹ • (p - x₀.p)‖ < 1 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
        calc
          ε⁻¹ * ‖p - x₀.p‖ < ε⁻¹ * (ε / 2) :=
            mul_lt_mul_of_pos_left hpdist (inv_pos.mpr hε)
          _ = 1 / 2 := by field_simp
      let z := (t / ε, y)
      have hzq : ‖y.q‖ < (1 / 2 : ℝ) ^ 3 := by norm_num at hyq ⊢; exact hyq
      have hzp : ‖y.p‖ < 1 / 2 := hyp
      have hzt : 1 / 8 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 := by
        have hratio : |t / ε| < 1 / 8 := by
          rw [abs_div, abs_of_pos hε]
          have hε8 : |t| < (1 / 8 : ℝ) * ε := by nlinarith [ht1]
          exact (div_lt_iff₀ hε).2 hε8
        have hratio' := abs_lt.mp hratio
        constructor <;> norm_num [z] <;> linarith
      have hzQ : z ∈ kineticUpperCylinder (d := d) (1 / 2) := by
        change 1 / 8 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
          ‖z.2.q‖ < (1 / 2 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 / 2
        exact ⟨hzt.1, hzt.2, hzq, hzp⟩
      refine ⟨z, hzQ, ?_, ?_⟩
      · change ε * (t / ε) = t
        field_simp [hε.ne']
      · apply (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).injective
        apply Prod.ext
        · simp [z, y, thermalRescaling, GKEK.Phase.mk, GKEK.Phase.q,
            GKEK.Phase.p, WithLp.homeomorphProd, WithLp.equiv_apply,
            WithLp.ofLp_fst, hε.ne', pow_ne_zero 2 hε.ne']
          field_simp [hε.ne', pow_ne_zero 2 hε.ne']
          module
        · simp [z, y, thermalRescaling, GKEK.Phase.mk, GKEK.Phase.q,
            GKEK.Phase.p, WithLp.homeomorphProd, WithLp.equiv_apply,
            WithLp.ofLp_snd, hε.ne']
    · exact kineticUpperPatchAEMeasurableBound ε hε hεle x₀ _ C V hV (hlocal x₀ hx₀)
  · classical
    let X := {x₀ : GKEK.Phase d // x₀ ∈ closure D₀}
    have hVopen : ∀ x₀ : X, IsOpen (V x₀.1) := by
      intro x₀
      exact kineticUpperPatchOpen ε V hV x₀.1
    have hcover : closure D₀ ⊆ ⋃ x₀ : X, V x₀.1 := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, kineticUpperPatchCenterMem ε hε V hV x⟩
    obtain ⟨s, hs⟩ := hD₀compact.elim_finite_subcover
      (fun x₀ : X => V x₀.1) hVopen hcover
    have hEach (i : X) : ∀ᵐ x ∂volume, x ∈ V i.1 → w x ≤ C := by
      exact (ae_restrict_iff' (hVopen i).measurableSet).1
        (kineticUpperPatchAEMeasurableBound ε hε hεle i.1 w C V hV
          (hlocal i.1 i.2))
    have hfinite : ∀ᵐ x ∂volume, ∀ i ∈ s, x ∈ V i.1 → w x ≤ C := by
      exact kineticUpperAEForallFinset volume s
        (fun i x => x ∈ V i.1 → w x ≤ C) (fun i hi => hEach i)
    have hfiniteD₀ : ∀ᵐ x ∂(volume.restrict D₀),
        ∀ i ∈ s, x ∈ V i.1 → w x ≤ C := ae_restrict_of_ae hfinite
    have hrestrict : volume.restrict D₀ ≤ volume.restrict (closure D₀) :=
      Measure.restrict_mono subset_closure le_rfl
    have hclosure : ∀ᵐ x ∂(volume.restrict (closure D₀)), x ∈ closure D₀ :=
      ae_restrict_mem (isClosed_closure.measurableSet)
    have hclosureD₀ : ∀ᵐ x ∂(volume.restrict D₀), x ∈ closure D₀ :=
      hclosure.filter_mono (ae_mono hrestrict)
    filter_upwards [hfiniteD₀, hclosureD₀] with x hx hxclosure
    have hxcover := hs hxclosure
    simp only [mem_iUnion, mem_iUnion] at hxcover
    rcases hxcover with ⟨i, hi, hxV⟩
    exact hx i hi hxV

end GKEK.Internal.Wells

end
