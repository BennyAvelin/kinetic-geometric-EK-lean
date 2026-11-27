/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.AffinePair
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.BoxCoordinates
public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # The J₂ path estimate for the kinetic HPI bound -/

@[expose] public section

open MeasureTheory
open ENNReal

namespace GKEK.Internal.Regularity

private def j2VelocityBall {d : ℕ} (r : ℝ) : Set (GKEK.Pos d) := {x | ‖x‖ < r}

private def j2PhaseCoordEquiv {d : ℕ} : GKEK.Phase d ≃ᵐ
    (GKEK.Pos d × GKEK.Pos d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv

private theorem j2PhaseCoordsMeasurable {d : ℕ} :
    Measurable (fun z : GKEK.Phase d => (z.q, z.p)) := by
  have hcoords : (fun z : GKEK.Phase d => (z.q, z.p)) = j2PhaseCoordEquiv := by
    funext z
    rfl
  rw [hcoords]
  exact j2PhaseCoordEquiv.measurable

private theorem j2LIntegralEquivWeighted {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (e : α ≃ᵐ α) (k : ℝ≥0∞)
    (hmap : Measure.map e μ = k • μ) (A : Set α) (F : α → ℝ≥0∞) :
    ∫⁻ x in A, F (e x) ∂μ = k * ∫⁻ y in e '' A, F y ∂μ := by
  have hmapR : Measure.map e (μ.restrict A) = (Measure.map e μ).restrict (e '' A) := by
    rw [e.measurableEmbedding.restrict_map]
    simp
  calc
    ∫⁻ x in A, F (e x) ∂μ = ∫⁻ x, F (e x) ∂μ.restrict A := rfl
    _ = ∫⁻ y, F y ∂Measure.map e (μ.restrict A) := by
      symm
      exact e.measurableEmbedding.lintegral_map F
    _ = ∫⁻ y in e '' A, F y ∂Measure.map e μ := by rw [← hmapR]
    _ = k * ∫⁻ y in e '' A, F y ∂μ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure]
      simp only [smul_eq_mul]

private theorem j2LIntegralEquivSetBound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (e : α ≃ᵐ α) (k : ℝ≥0∞)
    (hmap : Measure.map e μ = k • μ) (A B : Set α) (F : α → ℝ≥0∞)
    (hImage : e '' A ⊆ B) :
    ∫⁻ x in A, F (e x) ∂μ ≤ k * ∫⁻ y in B, F y ∂μ := by
  rw [j2LIntegralEquivWeighted μ e k hmap A F]
  gcongr

private theorem j2MomentumAffineBound {d : ℕ} (Δ : ℝ) (hΔ : 1 < Δ)
    (X : GKEK.Pos d) (hX : ‖X‖ < 2) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (H : GKEK.Pos d → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ v in j2VelocityBall (d := d) 1,
        ∫⁻ y in j2VelocityBall (d := d) 1,
          H (τ • v + (1 - τ) • (Δ⁻¹ • (X - y)))
            ∂(volume : Measure (GKEK.Pos d)) ∂volume ≤
      ENNReal.ofReal |((-Δ⁻¹ : ℝ) ^ d)⁻¹| *
        ∫⁻ _Y in j2VelocityBall (d := d) 4,
          ∫⁻ V in j2VelocityBall (d := d) 3, H V ∂volume ∂volume := by
  let B1 := j2VelocityBall (d := d) 1
  let B3 := j2VelocityBall (d := d) 3
  let B4 := j2VelocityBall (d := d) 4
  let a : ℝ := -Δ⁻¹
  let c : GKEK.Pos d := Δ⁻¹ • X
  let L : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d :=
    fun z => a • z.2 + (-1 : ℝ) • z.1 + c
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    fun z => (z.1 + (1 - τ) • L z, L z)
  have hΔpos : 0 < Δ := by linarith
  have hinvpos : 0 < Δ⁻¹ := inv_pos.mpr hΔpos
  have hinvlt : Δ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hΔ
  have ha : a ≠ 0 := by
    dsimp [a]
    exact neg_ne_zero.mpr (inv_ne_zero hΔpos.ne')
  have hMaps : Set.MapsTo F (B1 ×ˢ B1) (B3 ×ˢ B4) := by
    rintro ⟨v, y⟩ hxy
    rcases Set.mem_prod.mp hxy with ⟨hv, hy⟩
    have hvn : ‖v‖ < 1 := hv
    have hyn : ‖y‖ < 1 := hy
    have hZ : ‖Δ⁻¹ • (X - y)‖ < 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinvpos]
      have hsub : ‖X - y‖ < 3 := by
        calc
          ‖X - y‖ ≤ ‖X‖ + ‖y‖ := norm_sub_le _ _
          _ < 3 := by linarith
      calc
        Δ⁻¹ * ‖X - y‖ < Δ⁻¹ * 3 := mul_lt_mul_of_pos_left hsub hinvpos
        _ < 3 := by nlinarith
    have hL : ‖L (v, y)‖ < 4 := by
      have hLform : L (v, y) = Δ⁻¹ • (X - y) - v := by
        dsimp [L, a, c]
        module
      rw [hLform]
      calc
        ‖Δ⁻¹ • (X - y) - v‖ ≤ ‖Δ⁻¹ • (X - y)‖ + ‖v‖ := norm_sub_le _ _
        _ < 4 := by linarith
    have hVform : v + (1 - τ) • L (v, y) =
        τ • v + (1 - τ) • (Δ⁻¹ • (X - y)) := by
      rw [show L (v, y) = Δ⁻¹ • (X - y) - v by
        dsimp [L, a, c]
        module]
      module
    have hV : ‖v + (1 - τ) • L (v, y)‖ < 3 := by
      rw [hVform]
      have hτcomp : 0 ≤ 1 - τ := by linarith
      have hsum :
          ‖τ • v + (1 - τ) • (Δ⁻¹ • (X - y))‖ ≤
            τ * ‖v‖ + (1 - τ) * ‖Δ⁻¹ • (X - y)‖ := by
        calc
          _ ≤ ‖τ • v‖ + ‖(1 - τ) • (Δ⁻¹ • (X - y))‖ := norm_add_le _ _
          _ = τ * ‖v‖ + (1 - τ) * ‖Δ⁻¹ • (X - y)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0,
              norm_smul, Real.norm_eq_abs, abs_of_nonneg hτcomp]
      have hvpart : τ * ‖v‖ ≤ τ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hvn.le hτ0
      have hZpart : (1 - τ) * ‖Δ⁻¹ • (X - y)‖ ≤ (1 - τ) * 3 :=
        mul_le_mul_of_nonneg_left hZ.le hτcomp
      nlinarith
    change (F (v, y)).1 ∈ B3 ∧ (F (v, y)).2 ∈ B4
    simp only [F, B3, B4, j2VelocityBall]
    exact ⟨hV, hL⟩
  have hpair := hpi_setLIntegral_affinePair_le
    (μ := (volume : Measure (GKEK.Pos d))) a (-1) (1 - τ) c ha
    (B1 ×ˢ B1) (B3 ×ˢ B4) (fun z => H z.1) hMaps
  have hcoeff : ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| =
      ENNReal.ofReal |((-Δ⁻¹ : ℝ) ^ d)⁻¹| := by
    congr 2
    rw [show Module.finrank ℝ (GKEK.Pos d) = d by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
      exact finrank_euclideanSpace_fin]
  have hLHS :
      (∫⁻ v in B1, ∫⁻ y in B1,
        H (τ • v + (1 - τ) • (Δ⁻¹ • (X - y))) ∂volume ∂volume) =
      ∫⁻ z in B1 ×ˢ B1, H (F z).1 ∂(volume.prod (volume : Measure (GKEK.Pos d))) := by
    rw [← Measure.prod_restrict B1 B1, lintegral_prod]
    · apply lintegral_congr
      intro v
      apply lintegral_congr
      intro y
      have hform : (F (v, y)).1 = τ • v + (1 - τ) • (Δ⁻¹ • (X - y)) := by
        dsimp [F]
        rw [show L (v, y) = Δ⁻¹ • (X - y) - v by
          dsimp [L, a, c]
          module]
        module
      rw [hform]
    · exact (hH.comp (by fun_prop : Measurable fun z : GKEK.Pos d × GKEK.Pos d =>
        (F z).1)).aemeasurable
  have hHfirst : Measurable (fun z : GKEK.Pos d × GKEK.Pos d => H z.1) :=
    hH.comp measurable_fst
  have hRHS :
      (∫⁻ z in B3 ×ˢ B4, H z.1 ∂(volume.prod (volume : Measure (GKEK.Pos d)))) =
      ∫⁻ Y in B4, ∫⁻ V in B3, H V ∂volume ∂volume := by
    rw [← Measure.prod_restrict B3 B4, lintegral_prod]
    · simpa using (lintegral_lintegral_swap
        (μ := volume.restrict B3) (ν := volume.restrict B4)
        (f := fun V _Y => H V) hHfirst.aemeasurable)
    · exact hHfirst.aemeasurable
  calc
    ∫⁻ v in B1, ∫⁻ y in B1,
        H (τ • v + (1 - τ) • (Δ⁻¹ • (X - y))) ∂volume ∂volume =
      ∫⁻ z in B1 ×ˢ B1, H (F z).1 ∂(volume.prod (volume : Measure (GKEK.Pos d))) := hLHS
    _ ≤ ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| *
        ∫⁻ z in B3 ×ˢ B4, H z.1 ∂(volume.prod (volume : Measure (GKEK.Pos d))) := hpair
    _ = ENNReal.ofReal |((-Δ⁻¹ : ℝ) ^ d)⁻¹| *
        ∫⁻ Y in B4, ∫⁻ V in B3, H V ∂volume ∂volume := by rw [hcoeff, hRHS]

private theorem j2SpatialOuterBoxBound {d : ℕ} (Δ ε τ : ℝ)
    (hΔ : 1 < Δ) (hΔ3 : Δ ≤ 3) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (H : GKEK.Pos d × GKEK.Pos d → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ w in j2VelocityBall (d := d) 1,
        ∫⁻ x in j2VelocityBall (d := d) 1,
          ∫⁻ v in j2VelocityBall (d := d) 1,
            ∫⁻ y in j2VelocityBall (d := d) 1,
              H (x + ε • w,
                τ • v + (1 - τ) • (Δ⁻¹ • (x + ε • w - y)))
                  ∂volume ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (3 ^ d) *
        ∫⁻ _w in j2VelocityBall (d := d) 1,
          ∫⁻ X in j2VelocityBall (d := d) 2,
            ∫⁻ _Y in j2VelocityBall (d := d) 4,
              ∫⁻ V in j2VelocityBall (d := d) 3,
                H (X, V) ∂volume ∂volume ∂volume ∂volume := by
  let B1 := j2VelocityBall (d := d) 1
  let B2 := j2VelocityBall (d := d) 2
  let B3 := j2VelocityBall (d := d) 3
  let B4 := j2VelocityBall (d := d) 4
  let K : GKEK.Pos d → ℝ≥0∞ := fun X =>
    ∫⁻ Y in B4, ∫⁻ V in B3, H (X, V) ∂volume ∂volume
  let c : ℝ≥0∞ := ENNReal.ofReal (3 ^ d)
  have hcTop : c ≠ (∞ : ℝ≥0∞) := by simp [c]
  have hB1 : MeasurableSet B1 := by
    dsimp [B1, j2VelocityBall]
    exact measurableSet_lt measurable_norm measurable_const
  have hinner : Measurable (fun X : GKEK.Pos d =>
      ∫⁻ V, H (X, V) ∂volume.restrict B3) := by
    apply Measurable.lintegral_prod_right
    change Measurable (fun z : GKEK.Pos d × GKEK.Pos d => H z)
    exact hH
  have hKpair : Measurable (fun z : GKEK.Pos d × GKEK.Pos d =>
      ∫⁻ V, H (z.1, V) ∂volume.restrict B3) := hinner.comp measurable_fst
  have hK : Measurable K := by
    change Measurable (fun X : GKEK.Pos d =>
      ∫⁻ Y, ∫⁻ V, H (X, V) ∂volume.restrict B3 ∂volume.restrict B4)
    exact hKpair.lintegral_prod_right
  have hlocal : ∀ w ∈ B1, ∀ x ∈ B1,
      ∫⁻ v in B1, ∫⁻ y in B1,
        H (x + ε • w,
          τ • v + (1 - τ) • (Δ⁻¹ • (x + ε • w - y))) ∂volume ∂volume ≤
        c * K (x + ε • w) := by
    intro w hw x hx
    have hX : ‖x + ε • w‖ < 2 := by
      have hxnorm : ‖x‖ < 1 := by simpa [B1, j2VelocityBall] using hx
      have hwnorm : ‖w‖ < 1 := by simpa [B1, j2VelocityBall] using hw
      have hmul : ε * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) hε1
      calc
        ‖x + ε • w‖ ≤ ‖x‖ + ‖ε • w‖ := norm_add_le _ _
        _ = ‖x‖ + ε * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        _ ≤ ‖x‖ + ‖w‖ := by linarith
        _ < 2 := by linarith
    have hHX : Measurable (fun V : GKEK.Pos d => H (x + ε • w, V)) := by
      exact hH.comp (by fun_prop)
    have hbox := j2MomentumAffineBound Δ hΔ (x + ε • w) hX τ hτ0 hτ1
      (fun V => H (x + ε • w, V)) hHX
    calc
      ∫⁻ v in B1, ∫⁻ y in B1,
          H (x + ε • w,
            τ • v + (1 - τ) • (Δ⁻¹ • (x + ε • w - y))) ∂volume ∂volume ≤
        ENNReal.ofReal |((-Δ⁻¹) ^ d)⁻¹| * K (x + ε • w) := by
          simpa [K] using hbox
      _ ≤ c * K (x + ε • w) := by
          have hjac : ENNReal.ofReal |((-Δ⁻¹ : ℝ) ^ d)⁻¹| ≤ c := by
            have hΔpos : 0 < Δ := by linarith
            have habs : |((-Δ⁻¹ : ℝ) ^ d)⁻¹| = Δ ^ d := by
              rw [abs_inv, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hΔpos),
                inv_pow, inv_inv]
            rw [habs]
            dsimp [c]
            exact ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (by linarith) hΔ3 d)
          dsimp [c]
          exact mul_le_mul_left hjac (K (x + ε • w))
  have hshift (w : GKEK.Pos d) (hw : ‖w‖ < 1) :
      ∫⁻ x in B1, K (x + ε • w) ∂(volume : Measure (GKEK.Pos d)) ≤
        ∫⁻ X in B2, K X ∂(volume : Measure (GKEK.Pos d)) := by
    let e : GKEK.Pos d ≃ᵐ GKEK.Pos d :=
      (Homeomorph.addRight (ε • w)).toMeasurableEquiv
    have hmp : MeasurePreserving e (volume : Measure (GKEK.Pos d)) volume := by
      change MeasurePreserving (fun x : GKEK.Pos d => x + ε • w) volume volume
      exact measurePreserving_add_right volume (ε • w)
    have he : (e : GKEK.Pos d → GKEK.Pos d) = fun x => x + ε • w := by
      funext x
      rfl
    have hmap : Measure.map e (volume : Measure (GKEK.Pos d)) =
        (1 : ℝ≥0∞) • volume := by
      rw [hmp.map_eq]
      simp
    have himage : e '' B1 ⊆ B2 := by
      rintro X ⟨x, hx, rfl⟩
      have hxnorm : ‖x‖ < 1 := by simpa [B1, j2VelocityBall] using hx
      have hwnorm : ‖w‖ < 1 := by simpa [j2VelocityBall] using hw
      have hmul : ε * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) hε1
      calc
        ‖x + ε • w‖ ≤ ‖x‖ + ‖ε • w‖ := norm_add_le _ _
        _ = ‖x‖ + ε * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        _ ≤ ‖x‖ + ‖w‖ := by linarith
        _ < 2 := by linarith
    simpa only [he, one_mul] using
      (j2LIntegralEquivSetBound (volume : Measure (GKEK.Pos d)) e
        (1 : ℝ≥0∞) hmap B1 B2 K himage)
  calc
    ∫⁻ w in B1, ∫⁻ x in B1, ∫⁻ v in B1, ∫⁻ y in B1,
        H (x + ε • w,
          τ • v + (1 - τ) • (Δ⁻¹ • (x + ε • w - y)))
            ∂volume ∂volume ∂volume ∂volume ≤
      ∫⁻ w in B1, ∫⁻ x in B1, c * K (x + ε • w) ∂volume ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB1] with w hw
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB1] with x hx
        exact hlocal w hw x hx
    _ = c * ∫⁻ w in B1, ∫⁻ x in B1, K (x + ε • w) ∂volume ∂volume := by
      simp_rw [lintegral_const_mul' c _ hcTop]
    _ ≤ c * ∫⁻ w in B1, ∫⁻ X in B2, K X ∂volume ∂volume := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB1] with w hw
      exact hshift w (by simpa [B1, j2VelocityBall] using hw)
    _ = ENNReal.ofReal (3 ^ d) *
        ∫⁻ _w in B1, ∫⁻ X in B2, ∫⁻ _Y in B4, ∫⁻ V in B3,
          H (X, V) ∂volume ∂volume ∂volume ∂volume := by
            rfl

private def j2PresentTimeSet (η : ℝ) : Set ℝ :=
  {t | t ∈ Set.Ioc (-1 : ℝ) 0 ∧ t ≤ -η}

private def j2PastTimeSet : Set ℝ := Set.Ioc (-3 : ℝ) (-2)

private theorem j2TimeBoxBound {d : ℕ} (η ε τ : ℝ)
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (H : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ t in j2PresentTimeSet η, ∫⁻ s in j2PastTimeSet,
        ∫⁻ w in j2VelocityBall (d := d) 1,
          ∫⁻ x in j2VelocityBall (d := d) 1,
            ∫⁻ v in j2VelocityBall (d := d) 1,
              ∫⁻ y in j2VelocityBall (d := d) 1,
                H (t, (x + ε • w,
                  τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
                    ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (3 ^ d) *
        ∫⁻ t in j2PresentTimeSet η, ∫⁻ _s in j2PastTimeSet,
          ∫⁻ _w in j2VelocityBall (d := d) 1,
            ∫⁻ X in j2VelocityBall (d := d) 2,
              ∫⁻ _Y in j2VelocityBall (d := d) 4,
                ∫⁻ V in j2VelocityBall (d := d) 3,
                  H (t, (X, V)) ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
  let c : ℝ≥0∞ := ENNReal.ofReal (3 ^ d)
  have hcTop : c ≠ (∞ : ℝ≥0∞) := by simp [c]
  have hT : MeasurableSet (j2PresentTimeSet η) := by
    exact measurableSet_Ioc.inter (measurableSet_le measurable_id measurable_const)
  have hS : MeasurableSet j2PastTimeSet := measurableSet_Ioc
  have hlocal : ∀ t ∈ j2PresentTimeSet η, ∀ s ∈ j2PastTimeSet,
      ∫⁻ w in j2VelocityBall (d := d) 1, ∫⁻ x in j2VelocityBall (d := d) 1,
        ∫⁻ v in j2VelocityBall (d := d) 1, ∫⁻ y in j2VelocityBall (d := d) 1,
          H (t, (x + ε • w,
            τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
              ∂volume ∂volume ∂volume ∂volume ≤
        c * ∫⁻ _w in j2VelocityBall (d := d) 1,
          ∫⁻ X in j2VelocityBall (d := d) 2,
            ∫⁻ _Y in j2VelocityBall (d := d) 4,
              ∫⁻ V in j2VelocityBall (d := d) 3,
                H (t, (X, V)) ∂volume ∂volume ∂volume ∂volume := by
    intro t ht s hs
    have hΔ : 1 < t - s := by
      rcases ht with ⟨⟨ht0, _⟩, _⟩
      rcases hs with ⟨hs0, _⟩
      linarith
    have hΔ3 : t - s ≤ 3 := by
      rcases ht with ⟨⟨_, ht1⟩, _⟩
      rcases hs with ⟨hs0, _⟩
      linarith
    have hHt : Measurable (fun z : GKEK.Pos d × GKEK.Pos d => H (t, z)) := by
      exact hH.comp (by fun_prop)
    simpa [c] using j2SpatialOuterBoxBound (t - s) ε τ hΔ hΔ3 hε0 hε1
      hτ0 hτ1 (fun z => H (t, z)) hHt
  calc
    ∫⁻ t in j2PresentTimeSet η, ∫⁻ s in j2PastTimeSet,
        ∫⁻ w in j2VelocityBall (d := d) 1,
          ∫⁻ x in j2VelocityBall (d := d) 1,
            ∫⁻ v in j2VelocityBall (d := d) 1,
              ∫⁻ y in j2VelocityBall (d := d) 1,
                H (t, (x + ε • w,
                  τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
                    ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume ≤
      ∫⁻ t in j2PresentTimeSet η, ∫⁻ s in j2PastTimeSet,
        c * ∫⁻ _w in j2VelocityBall (d := d) 1,
          ∫⁻ X in j2VelocityBall (d := d) 2,
            ∫⁻ _Y in j2VelocityBall (d := d) 4,
              ∫⁻ V in j2VelocityBall (d := d) 3,
                H (t, (X, V)) ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT] with t ht
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with s hs
      exact hlocal t ht s hs
    _ = c * ∫⁻ t in j2PresentTimeSet η, ∫⁻ s in j2PastTimeSet,
          ∫⁻ _w in j2VelocityBall (d := d) 1,
            ∫⁻ X in j2VelocityBall (d := d) 2,
              ∫⁻ _Y in j2VelocityBall (d := d) 4,
                ∫⁻ V in j2VelocityBall (d := d) 3,
                  H (t, (X, V)) ∂volume ∂volume ∂volume ∂volume
                    ∂volume ∂volume := by
      simp_rw [lintegral_const_mul' c _ hcTop]
    _ = ENNReal.ofReal (3 ^ d) *
          ∫⁻ t in j2PresentTimeSet η, ∫⁻ _s in j2PastTimeSet,
            ∫⁻ _w in j2VelocityBall (d := d) 1,
              ∫⁻ X in j2VelocityBall (d := d) 2,
                ∫⁻ _Y in j2VelocityBall (d := d) 4,
                  ∫⁻ V in j2VelocityBall (d := d) 3,
                    H (t, (X, V)) ∂volume ∂volume ∂volume ∂volume
                      ∂volume ∂volume := by rfl

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. The
fixed-time momentum interpolation is an affine change of variables; Tonelli then places the path
image in the stated smoothing box with a constant independent of `ε`, `η`, and `τ`. -/
theorem hpi_lintegral_j2_path_le {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η τ : ℝ), 0 < ε → ε ≤ 1 → 0 < η →
      τ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (H : ℝ × GKEK.Phase d → ℝ≥0∞), Measurable H →
        let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
        let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0)
        let U' := {z : ℝ × GKEK.Phase d |
          -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
        let X := fun (z z' : ℝ × GKEK.Phase d) => z.2.q + ε • z'.2.p
        let W := fun (z z' : ℝ × GKEK.Phase d) =>
          (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
        (∫⁻ a, H (let z := a.1; let z' := a.2;
          (z.1, GKEK.Phase.mk (X z z')
            (τ • z.2.p + (1 - τ) • W z z'))) ∂((volume.restrict Q).prod
              (volume.restrict Qpast))) ≤ ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
  let B1 : Set (GKEK.Pos d) := j2VelocityBall (d := d) 1
  let B2 : Set (GKEK.Pos d) := j2VelocityBall (d := d) 2
  let B3 : Set (GKEK.Pos d) := j2VelocityBall (d := d) 3
  let B4 : Set (GKEK.Pos d) := j2VelocityBall (d := d) 4
  let m1 : ℝ := ((volume : Measure (GKEK.Pos d)) B1).toReal
  let m4 : ℝ := ((volume : Measure (GKEK.Pos d)) B4).toReal
  let C : ℝ := 3 ^ d * (1 + m1) * (1 + m4)
  have hB1sub : B1 ⊆ Metric.closedBall (0 : GKEK.Pos d) 1 := by
    intro x hx
    change ‖x‖ < 1 at hx
    change dist x 0 ≤ 1
    simpa [dist_eq_norm] using hx.le
  have hB4sub : B4 ⊆ Metric.closedBall (0 : GKEK.Pos d) 4 := by
    intro x hx
    change ‖x‖ < 4 at hx
    change dist x 0 ≤ 4
    simpa [dist_eq_norm] using hx.le
  have hB1finite : (volume : Measure (GKEK.Pos d)) B1 < ∞ :=
    (measure_mono hB1sub).trans_lt measure_closedBall_lt_top
  have hB4finite : (volume : Measure (GKEK.Pos d)) B4 < ∞ :=
    (measure_mono hB4sub).trans_lt measure_closedBall_lt_top
  have hm1 : 0 ≤ m1 := ENNReal.toReal_nonneg
  have hm4 : 0 ≤ m4 := ENNReal.toReal_nonneg
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro ε η τ hε hε1 hη hτ H hH
    let T : Set ℝ := j2PresentTimeSet η
    let S : Set ℝ := j2PastTimeSet
    let Q : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ∩
        {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
    let Qpast : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
    let U' : Set (ℝ × GKEK.Phase d) :=
      {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
    have hQ : Q = {z : ℝ × GKEK.Phase d |
        z.1 ∈ T ∧ z.2.q ∈ B1 ∧ z.2.p ∈ B1} := by
      ext z
      simp [Q, T, j2PresentTimeSet, B1, j2VelocityBall,
        GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        and_assoc, and_left_comm, and_comm]
    have hQpast : Qpast = {z : ℝ × GKEK.Phase d |
        z.1 ∈ S ∧ z.2.q ∈ B1 ∧ z.2.p ∈ B1} := by
      ext z
      simp [Qpast, S, j2PastTimeSet, B1, j2VelocityBall,
        GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        and_assoc, and_left_comm, and_comm]; norm_num
    let G : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ≥0∞ :=
      fun a =>
        let z := a.1
        let z' := a.2
        let X := z.2.q + ε • z'.2.p
        let W := (z.1 - z'.1)⁻¹ • (X - z'.2.q)
        H (z.1, GKEK.Phase.mk X (τ • z.2.p + (1 - τ) • W))
    have hphaseCoords : Measurable (fun z : GKEK.Phase d => (z.q, z.p)) :=
      j2PhaseCoordsMeasurable (d := d)
    have hq : Measurable (fun z : GKEK.Phase d => z.q) :=
      measurable_fst.comp hphaseCoords
    have hp : Measurable (fun z : GKEK.Phase d => z.p) :=
      measurable_snd.comp hphaseCoords
    have hmk : Measurable (fun z : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk z.1 z.2) := by
      have heq : (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) =
          (j2PhaseCoordEquiv (d := d)).symm := by
        funext z
        rfl
      rw [heq]
      exact (j2PhaseCoordEquiv (d := d)).symm.measurable
    have hG : Measurable G := by
      dsimp [G]
      have hcoords : Measurable (fun a :
          (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          (a.1.2.q + ε • a.2.2.p,
            τ • a.1.2.p + (1 - τ) • ((a.1.1 - a.2.1)⁻¹ •
              (a.1.2.q + ε • a.2.2.p - a.2.2.q)))) := by
        fun_prop
      have hphase : Measurable (fun a :
          (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          GKEK.Phase.mk
            (a.1.2.q + ε • a.2.2.p)
            (τ • a.1.2.p + (1 - τ) • ((a.1.1 - a.2.1)⁻¹ •
              (a.1.2.q + ε • a.2.2.p - a.2.2.q)))) := by
        exact hmk.comp hcoords
      have htime : Measurable (fun a :
          (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => a.1.1) :=
        measurable_fst.comp measurable_fst
      exact hH.comp (htime.prodMk hphase)
    have hF : Measurable (fun z : ℝ × GKEK.Phase d =>
        ∫⁻ z', G (z, z') ∂volume.restrict Qpast) := hG.lintegral_prod_right'
    have hInner (z : ℝ × GKEK.Phase d) :
        ∫⁻ z' in Qpast, G (z, z') ∂volume =
          ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
            G (z, (s, GKEK.Phase.mk y w)) ∂volume ∂volume ∂volume := by
      simpa [Qpast, hQpast] using
        (hpi_lintegral_timePhase_box S B1 B1 (fun z' => G (z, z'))
          (hG.comp (by fun_prop)))
    have hInnerCoord (t : ℝ) (x v : GKEK.Pos d) :
        ∫⁻ z' in Qpast, G ((t, GKEK.Phase.mk x v), z') ∂volume =
          ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
            H (t, GKEK.Phase.mk (x + ε • w)
              (τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
                ∂volume ∂volume ∂volume := by
      simpa [G, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
        hInner (t, GKEK.Phase.mk x v)
    have hOuterBox :
        ∫⁻ z in Q, ∫⁻ z' in Qpast, G (z, z') ∂volume ∂volume =
          ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
            ∫⁻ z' in Qpast, G ((t, GKEK.Phase.mk x v), z')
              ∂volume ∂volume ∂volume ∂volume := by
      rw [hQ]
      exact hpi_lintegral_timePhase_box T B1 B1
        (fun z => ∫⁻ z' in Qpast, G (z, z') ∂volume) hF
    have hCoord :
        (∫⁻ a, G a ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
          ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
            ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
              H (t, GKEK.Phase.mk (x + ε • w)
                (τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
                  ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
      calc
        (∫⁻ a, G a ∂((volume.restrict Q).prod (volume.restrict Qpast))) =
            ∫⁻ z in Q, ∫⁻ z' in Qpast, G (z, z') ∂volume ∂volume :=
          lintegral_prod _ hG.aemeasurable
        _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
              ∫⁻ z' in Qpast, G ((t, GKEK.Phase.mk x v), z')
                ∂volume ∂volume ∂volume ∂volume := hOuterBox
        _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
              ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
                H (t, GKEK.Phase.mk (x + ε • w)
                  (τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
                    ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro x
          apply lintegral_congr
          intro v
          exact hInnerCoord t x v
    let Fpair : ℝ → (GKEK.Pos d × GKEK.Pos d) ×
        (ℝ × (GKEK.Pos d × GKEK.Pos d)) → ℝ≥0∞ := fun t p =>
      H (t, GKEK.Phase.mk (p.1.1 + ε • p.2.2.2)
        (τ • p.1.2 + (1 - τ) • ((t - p.2.1)⁻¹ •
          (p.1.1 + ε • p.2.2.2 - p.2.2.1))))
    have hFpair (t : ℝ) : Measurable (fun p => Fpair t p) := by
      dsimp [Fpair]
      have hcoords : Measurable (fun p :
          (GKEK.Pos d × GKEK.Pos d) × (ℝ × (GKEK.Pos d × GKEK.Pos d)) =>
          (p.1.1 + ε • p.2.2.2,
            τ • p.1.2 + (1 - τ) • ((t - p.2.1)⁻¹ •
              (p.1.1 + ε • p.2.2.2 - p.2.2.1)))) := by
        fun_prop
      have htconst : Measurable (fun _ :
          (GKEK.Pos d × GKEK.Pos d) × (ℝ × (GKEK.Pos d × GKEK.Pos d)) => t) := by
        fun_prop
      exact hH.comp (htconst.prodMk (hmk.comp hcoords))
    let J : ℝ → GKEK.Pos d → GKEK.Pos d → ℝ →
        GKEK.Pos d → GKEK.Pos d → ℝ≥0∞ := fun t x v s y w =>
      Fpair t ((x, v), (s, (y, w)))
    have hReorder :
        (∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1, ∫⁻ s in S,
          ∫⁻ y in B1, ∫⁻ w in B1, J t x v s y w
            ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume) =
          ∫⁻ t in T, ∫⁻ s in S, ∫⁻ w in B1, ∫⁻ x in B1,
            ∫⁻ v in B1, ∫⁻ y in B1, J t x v s y w
              ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
      calc
        _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1, ∫⁻ s in S,
              ∫⁻ w in B1, ∫⁻ y in B1, J t x v s y w
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro x
          apply lintegral_congr
          intro v
          apply lintegral_congr
          intro s
          exact lintegral_lintegral_swap
            (μ := volume.restrict B1) (ν := volume.restrict B1)
            (f := fun y w => J t x v s y w)
            (by fun_prop)
        _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ s in S, ∫⁻ v in B1,
              ∫⁻ w in B1, ∫⁻ y in B1, J t x v s y w
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro x
          exact lintegral_lintegral_swap
            (μ := volume.restrict B1) (ν := volume.restrict S)
            (f := fun v s => ∫⁻ w in B1, ∫⁻ y in B1, J t x v s y w
              ∂volume ∂volume) (by fun_prop)
        _ = ∫⁻ t in T, ∫⁻ s in S, ∫⁻ x in B1, ∫⁻ v in B1,
              ∫⁻ w in B1, ∫⁻ y in B1, J t x v s y w
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          exact lintegral_lintegral_swap
            (μ := volume.restrict B1) (ν := volume.restrict S)
            (f := fun x s => ∫⁻ v in B1, ∫⁻ w in B1, ∫⁻ y in B1,
              J t x v s y w ∂volume ∂volume ∂volume) (by fun_prop)
        _ = ∫⁻ t in T, ∫⁻ s in S, ∫⁻ x in B1, ∫⁻ w in B1,
              ∫⁻ v in B1, ∫⁻ y in B1, J t x v s y w
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro s
          apply lintegral_congr
          intro x
          exact lintegral_lintegral_swap
            (μ := volume.restrict B1) (ν := volume.restrict B1)
            (f := fun v w => ∫⁻ y in B1, J t x v s y w ∂volume)
            (by fun_prop)
        _ = ∫⁻ t in T, ∫⁻ s in S, ∫⁻ w in B1, ∫⁻ x in B1,
              ∫⁻ v in B1, ∫⁻ y in B1, J t x v s y w
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro s
          exact lintegral_lintegral_swap
            (μ := volume.restrict B1) (ν := volume.restrict B1)
            (f := fun x w => ∫⁻ v in B1, ∫⁻ y in B1,
              J t x v s y w ∂volume ∂volume) (by fun_prop)
    let Hcoord : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ≥0∞ :=
      fun z => H (z.1, GKEK.Phase.mk z.2.1 z.2.2)
    have hHcoord : Measurable Hcoord := by
      dsimp [Hcoord]
      exact hH.comp (by fun_prop)
    have hTime := j2TimeBoxBound η ε τ hη hε hε1 hτ.1 hτ.2 Hcoord hHcoord
    have hB1vol : ((volume : Measure (GKEK.Pos d)) B1) = ENNReal.ofReal m1 := by
      exact (ENNReal.ofReal_toReal hB1finite.ne).symm
    have hB4vol : ((volume : Measure (GKEK.Pos d)) B4) = ENNReal.ofReal m4 := by
      exact (ENNReal.ofReal_toReal hB4finite.ne).symm
    have hDummy :
        (∫⁻ t in T, ∫⁻ s in S, ∫⁻ _w in B1,
          ∫⁻ X in B2, ∫⁻ _Y in B4, ∫⁻ V in B3,
            Hcoord (t, (X, V)) ∂volume ∂volume ∂volume ∂volume
              ∂volume ∂volume) =
        ((volume : Measure (GKEK.Pos d)) B1) *
          ((volume : Measure (GKEK.Pos d)) B4) *
            ∫⁻ t in T, ∫⁻ X in B2, ∫⁻ V in B3,
              Hcoord (t, (X, V)) ∂volume ∂volume ∂volume := by
      simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
        Set.subset_univ, inf_of_le_right, S, j2PastTimeSet, Real.volume_Ioc]
      have hvolTop :
          ((volume : Measure (GKEK.Pos d)) B1) *
            ((volume : Measure (GKEK.Pos d)) B4) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top hB1finite.ne hB4finite.ne
      have hfactor (t : ℝ) :
          (∫⁻ X in B2,
            (∫⁻ V in B3, Hcoord (t, (X, V)) ∂volume) *
              ((volume : Measure (GKEK.Pos d)) B4) ∂volume) =
            ((volume : Measure (GKEK.Pos d)) B4) *
              ∫⁻ X in B2, ∫⁻ V in B3,
                Hcoord (t, (X, V)) ∂volume ∂volume := by
        calc
          _ = ∫⁻ X in B2,
                ((volume : Measure (GKEK.Pos d)) B4) *
                  (∫⁻ V in B3, Hcoord (t, (X, V)) ∂volume) ∂volume := by
                apply lintegral_congr
                intro X
                exact mul_comm _ _
          _ = _ := lintegral_const_mul' _ _ hB4finite.ne
      calc
        _ = ∫⁻ t in T,
              (((volume : Measure (GKEK.Pos d)) B1) *
                ((volume : Measure (GKEK.Pos d)) B4)) *
                (∫⁻ X in B2, ∫⁻ V in B3, Hcoord (t, (X, V)) ∂volume ∂volume)
                ∂volume := by
          apply lintegral_congr
          intro t
          rw [hfactor]
          norm_num
          ac_rfl
        _ = ((volume : Measure (GKEK.Pos d)) B1) *
              ((volume : Measure (GKEK.Pos d)) B4) *
              ∫⁻ t in T, ∫⁻ X in B2, ∫⁻ V in B3,
                Hcoord (t, (X, V)) ∂volume ∂volume ∂volume := by
          rw [lintegral_const_mul' _ _ hvolTop]
    have hOutputBox :
        (∫⁻ t in T, ∫⁻ X in B2, ∫⁻ V in B3,
          Hcoord (t, (X, V)) ∂volume ∂volume ∂volume) ≤
          ∫⁻ z in U', H z ∂volume := by
      have hbox := hpi_lintegral_timePhase_box T B2 B3 H hH
      have hsubset :
          {z : ℝ × GKEK.Phase d | z.1 ∈ T ∧ z.2.q ∈ B2 ∧ z.2.p ∈ B3} ⊆ U' := by
        intro z hz
        rcases hz with ⟨ht, hq, hp⟩
        have hqnorm : ‖z.2.q‖ < 2 := hq
        have hpnorm : ‖z.2.p‖ < 3 := hp
        rcases ht with ⟨⟨htlo, _⟩, hthi⟩
        refine ⟨by linarith, ?_, by linarith, by linarith⟩
        have hhalf : -η < -η / 2 := by linarith
        linarith
      rw [← hbox]
      exact lintegral_mono_set hsubset
    have hcoef :
        ((volume : Measure (GKEK.Pos d)) B1) *
          ((volume : Measure (GKEK.Pos d)) B4) ≤ ENNReal.ofReal ((1 + m1) * (1 + m4)) := by
      calc
        _ = ENNReal.ofReal m1 * ENNReal.ofReal m4 := by rw [hB1vol, hB4vol]
        _ = ENNReal.ofReal (m1 * m4) := (ENNReal.ofReal_mul hm1).symm
        _ ≤ ENNReal.ofReal ((1 + m1) * (1 + m4)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hm1 hm4])
    have hfinal :
        (∫⁻ a, G a ∂((volume.restrict Q).prod (volume.restrict Qpast))) ≤
          ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
      calc
        _ = ∫⁻ t in T, ∫⁻ s in S, ∫⁻ w in B1, ∫⁻ x in B1,
              ∫⁻ v in B1, ∫⁻ y in B1,
                H (t, GKEK.Phase.mk (x + ε • w)
                  (τ • v + (1 - τ) • ((t - s)⁻¹ • (x + ε • w - y))))
                    ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          exact hCoord.trans hReorder
        _ ≤ ENNReal.ofReal (3 ^ d) *
              ∫⁻ t in T, ∫⁻ _s in S, ∫⁻ _w in B1,
                ∫⁻ X in B2, ∫⁻ _Y in B4, ∫⁻ V in B3,
                  Hcoord (t, (X, V)) ∂volume ∂volume ∂volume ∂volume
                    ∂volume ∂volume := hTime
        _ ≤ ENNReal.ofReal (3 ^ d) *
              (ENNReal.ofReal ((1 + m1) * (1 + m4)) *
                ∫⁻ t in T, ∫⁻ X in B2, ∫⁻ V in B3,
                  Hcoord (t, (X, V)) ∂volume ∂volume ∂volume) := by
            rw [hDummy]
            gcongr
        _ ≤ ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
            have hC : ENNReal.ofReal (3 ^ d) *
                ENNReal.ofReal ((1 + m1) * (1 + m4)) = ENNReal.ofReal C := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              dsimp [C]
              ring
            calc
              _ = (ENNReal.ofReal (3 ^ d) *
                    ENNReal.ofReal ((1 + m1) * (1 + m4))) *
                    ∫⁻ t in T, ∫⁻ X in B2, ∫⁻ V in B3,
                      Hcoord (t, (X, V)) ∂volume ∂volume ∂volume := by
                    rw [← mul_assoc]
              _ = ENNReal.ofReal C *
                    ∫⁻ t in T, ∫⁻ X in B2, ∫⁻ V in B3,
                      Hcoord (t, (X, V)) ∂volume ∂volume ∂volume := by
                    rw [hC]
              _ ≤ ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
                    gcongr
    simpa [G, Q, Qpast, U'] using hfinal

end GKEK.Internal.Regularity
