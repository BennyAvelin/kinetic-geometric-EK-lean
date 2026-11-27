/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsLayers

/-!
# Chart-layer `L²` bound for the kinetic path-access error

The side-value error on the active part of a rectangle `I × T` in chart coordinates is bounded in
`L²` by the two side layers of equation (cp:eq:kinetic-cs-layers). -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Diffusive

section ChartLayerL2

variable {d : ℕ}

/-- The affine chart `(s, y) ↦ z + P (s, y)` is a homeomorphism. -/
private noncomputable def chartLayerL2Homeo (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₜ GKEK.Phase d :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toHomeomorph).trans P.toHomeomorph).trans
    (Homeomorph.addLeft z)

private theorem chartLayerL2_homeo_apply (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :
    chartLayerL2Homeo z P p = z + P (WithLp.toLp 2 p) := rfl

private theorem chartLayerL2_measurableEmbedding (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    MeasurableEmbedding
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 p)) :=
  (chartLayerL2Homeo z P).measurableEmbedding

private theorem chartLayerL2_continuous (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 p)) :=
  (chartLayerL2Homeo z P).continuous

/-- A bounded measurable function is integrable on a set of finite measure. -/
private theorem chartLayerL2_integrableOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s < ⊤) {f : α → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : IntegrableOn f s μ :=
  Measure.integrableOn_of_bounded hs.ne hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

/-- The chart-coordinate set describing the left layer. -/
private def chartLayerL2Minus (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (δ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
  {p | p.1 < 0 ∧ δ < g p.1 ∧ g p.1 < 2 * δ ∧ G p.2 < (1 / 32 : ℝ) * δ}

/-- The chart-coordinate set describing the right layer. -/
private def chartLayerL2Plus (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (δ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
  {p | 0 < p.1 ∧ δ < g p.1 ∧ g p.1 < 2 * δ ∧ G p.2 < (1 / 32 : ℝ) * δ}

private theorem chartLayerL2_layerMinus (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    kineticCsLayerMinus z P g G δ =
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 p)) ''
        chartLayerL2Minus g G δ := by
  rw [(kineticCsLayers z P g G δ hδ).1]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨WithLp.ofLp c, hc, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨WithLp.toLp 2 p, hp, rfl⟩

private theorem chartLayerL2_layerPlus (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    kineticCsLayerPlus z P g G δ =
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 p)) ''
        chartLayerL2Plus g G δ := by
  rw [(kineticCsLayers z P g G δ hδ).2]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨WithLp.ofLp c, hc, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨WithLp.toLp 2 p, hp, rfl⟩

private theorem chartLayerL2_measurableMinus (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (hg : Continuous g) (hG : Continuous G)
    (δ : ℝ) : MeasurableSet (chartLayerL2Minus (d := d) g G δ) :=
  (measurableSet_lt measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const (hg.measurable.comp measurable_fst)).inter
      ((measurableSet_lt (hg.measurable.comp measurable_fst) measurable_const).inter
        (measurableSet_lt (hG.measurable.comp measurable_snd) measurable_const)))

private theorem chartLayerL2_measurablePlus (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (hg : Continuous g) (hG : Continuous G)
    (δ : ℝ) : MeasurableSet (chartLayerL2Plus (d := d) g G δ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const (hg.measurable.comp measurable_fst)).inter
      ((measurableSet_lt (hg.measurable.comp measurable_fst) measurable_const).inter
        (measurableSet_lt (hG.measurable.comp measurable_snd) measurable_const)))

private theorem chartLayerL2_boxFinite (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ)
    (hgb : Bornology.IsBounded {s | g s < 2 * δ})
    (hGb : Bornology.IsBounded {y | G y < (1 / 32 : ℝ) * δ}) :
    volume ({s | g s < 2 * δ} ×ˢ {y | G y < (1 / 32 : ℝ) * δ} :
      Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) < ⊤ :=
  (hgb.prod hGb).measure_lt_top

private theorem chartLayerL2_minusFinite (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ)
    (hgb : Bornology.IsBounded {s | g s < 2 * δ})
    (hGb : Bornology.IsBounded {y | G y < (1 / 32 : ℝ) * δ}) :
    volume (chartLayerL2Minus (d := d) g G δ) < ⊤ :=
  lt_of_le_of_lt
    (measure_mono (show chartLayerL2Minus g G δ ⊆
      {s | g s < 2 * δ} ×ˢ {y | G y < (1 / 32 : ℝ) * δ} from
        fun _ hp => ⟨hp.2.2.1, hp.2.2.2⟩))
    (chartLayerL2_boxFinite g G δ hgb hGb)

private theorem chartLayerL2_plusFinite (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ)
    (hgb : Bornology.IsBounded {s | g s < 2 * δ})
    (hGb : Bornology.IsBounded {y | G y < (1 / 32 : ℝ) * δ}) :
    volume (chartLayerL2Plus (d := d) g G δ) < ⊤ :=
  lt_of_le_of_lt
    (measure_mono (show chartLayerL2Plus g G δ ⊆
      {s | g s < 2 * δ} ×ˢ {y | G y < (1 / 32 : ℝ) * δ} from
        fun _ hp => ⟨hp.2.2.1, hp.2.2.2⟩))
    (chartLayerL2_boxFinite g G δ hgb hGb)

private theorem chartLayerL2_sqrt_add {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ u + v) :
    Real.sqrt w ≤ Real.sqrt u + Real.sqrt v := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h1 := Real.sq_sqrt hu
  have h2 := Real.sq_sqrt hv
  nlinarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

/-- Pointwise bound on the weighted side error. -/
private theorem chartLayerL2_abs_le_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b = 0 ∨ b = 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]
  rcases hb with rfl | rfl <;> constructor <;> linarith [ha.1, ha.2]

end ChartLayerL2

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-access-error), proof of: on the active
part of the rectangle `I × T`, the side-value error of `h` in chart coordinates is controlled in
`L²` by the two side layers `kineticCsLayerMinus` and `kineticCsLayerPlus`. -/
theorem kineticCsPathAccessChartLayerL2 {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (hg : Continuous g) (hG : Continuous G)
    (hgzero : g 0 = 0) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hI : MeasurableSet I) (hvol : volume (I ×ˢ Y) < ⊤) (h : GKEK.Phase d → ℝ)
    (hh : Measurable h) (hUnit : ∀ x, h x ∈ Icc (0 : ℝ) 1) (δ : ℝ) (hδ : 0 < δ)
    (hgb : Bornology.IsBounded {s | g s < 2 * δ})
    (hGb : Bornology.IsBounded {y | G y < (1 / 32 : ℝ) * δ})
    (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (hAct : ∀ s ∈ I, ψ s ≠ 0 → δ < g s ∧ g s < 2 * δ)
    (hMP : MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => z + P (WithLp.toLp 2 p))
      volume volume)
    (hY : MeasurableSet Y) :
    let T := {y | y ∈ Y ∧ G y < (1 / 32 : ℝ) * δ}
    let W := fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      if ψ p.1 ≠ 0 then |h (z + P (WithLp.toLp 2 p)) - (if p.1 < 0 then (1 : ℝ) else 0)| else 0
    MemLp W 2 (volume.restrict (I ×ˢ T)) ∧
      Real.sqrt (∫ p in I ×ˢ T, W p ^ 2) ≤
        Real.sqrt (∫ x in kineticCsLayerMinus z P g G δ, |h x - 1| ^ 2) +
          Real.sqrt (∫ x in kineticCsLayerPlus z P g G δ, |h x| ^ 2) := by
  intro T W
  set Φ : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
    fun p => z + P (WithLp.toLp 2 p) with hΦ
  have hΦc : Continuous Φ := chartLayerL2_continuous z P
  have hemb : MeasurableEmbedding Φ := chartLayerL2_measurableEmbedding z P
  have hTm : MeasurableSet T :=
    hY.inter (measurableSet_lt (hG.measurable) measurable_const)
  have hJm : MeasurableSet (I ×ˢ T) := hI.prod hTm
  have hJfin : volume (I ×ˢ T) < ⊤ :=
    lt_of_le_of_lt (measure_mono (prod_mono subset_rfl fun y hy => hy.1)) hvol
  have : IsFiniteMeasure (volume.restrict (I ×ˢ T)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hJfin⟩
  -- measurability and boundedness of `W`
  have hside : Measurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => if p.1 < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const
  have hAm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) | ψ p.1 ≠ 0} :=
    (hψ.comp measurable_fst) (measurableSet_singleton (0 : ℝ)).compl
  have hWm : Measurable W :=
    Measurable.ite hAm
      ((((hh.comp hΦc.measurable).sub hside)).norm) measurable_const
  have hWb : ∀ p, |W p| ≤ 1 := by
    intro p
    by_cases hp : ψ p.1 ≠ 0
    · have hb : (if p.1 < 0 then (1 : ℝ) else 0) = 0 ∨ (if p.1 < 0 then (1 : ℝ) else 0) = 1 := by
        split_ifs <;> simp
      simpa [W, hp, abs_abs] using chartLayerL2_abs_le_one (hUnit (Φ p)) hb
    · have hp0 : ψ p.1 = 0 := not_not.1 hp
      simp [W, hp0]
  have hmem : MemLp W 2 (volume.restrict (I ×ˢ T)) :=
    MemLp.of_bound hWm.aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hWb p)
  refine ⟨hmem, ?_⟩
  -- the two layers in chart coordinates
  set SM := chartLayerL2Minus (d := d) g G δ with hSM
  set SP := chartLayerL2Plus (d := d) g G δ with hSP
  have hSMm : MeasurableSet SM := chartLayerL2_measurableMinus g G hg hG δ
  have hSPm : MeasurableSet SP := chartLayerL2_measurablePlus g G hg hG δ
  have hSMf : volume SM < ⊤ := chartLayerL2_minusFinite g G δ hgb hGb
  have hSPf : volume SP < ⊤ := chartLayerL2_plusFinite g G δ hgb hGb
  set FM : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p => |h (Φ p) - 1| ^ 2 with hFM
  set FP : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun p => |h (Φ p)| ^ 2 with hFP
  have hFMm : Measurable FM := ((hh.comp hΦc.measurable).sub measurable_const).norm.pow_const 2
  have hFPm : Measurable FP := (hh.comp hΦc.measurable).norm.pow_const 2
  have hFMb : ∀ p, |FM p| ≤ 1 := by
    intro p
    have := chartLayerL2_abs_le_one (hUnit (Φ p)) (Or.inr rfl)
    rw [hFM]
    simp only [abs_pow, abs_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  have hFPb : ∀ p, |FP p| ≤ 1 := by
    intro p
    have := chartLayerL2_abs_le_one (hUnit (Φ p)) (Or.inl rfl)
    rw [hFP]
    simp only [abs_pow, abs_abs]
    have h1 : |h (Φ p)| ≤ 1 := by simpa using this
    exact pow_le_one₀ (abs_nonneg _) h1
  have hFMi : IntegrableOn FM SM := chartLayerL2_integrableOn hSMf hFMm 1 hFMb
  have hFPi : IntegrableOn FP SP := chartLayerL2_integrableOn hSPf hFPm 1 hFPb
  -- transfer of the layer integrals to chart coordinates
  have hMinus : ∫ x in kineticCsLayerMinus z P g G δ, |h x - 1| ^ 2 = ∫ p in SM, FM p := by
    rw [chartLayerL2_layerMinus z P g G δ hδ]
    exact hMP.setIntegral_image_emb hemb (fun x => |h x - 1| ^ 2) SM
  have hPlus : ∫ x in kineticCsLayerPlus z P g G δ, |h x| ^ 2 = ∫ p in SP, FP p := by
    rw [chartLayerL2_layerPlus z P g G δ hδ]
    exact hMP.setIntegral_image_emb hemb (fun x => |h x| ^ 2) SP
  rw [hMinus, hPlus]
  -- pointwise domination on the rectangle
  have hpt : ∀ p ∈ I ×ˢ T, W p ^ 2 ≤ SM.indicator FM p + SP.indicator FP p := by
    intro p hp
    have hn1 : 0 ≤ SM.indicator FM p := indicator_nonneg (fun _ _ => sq_nonneg _) p
    have hn2 : 0 ≤ SP.indicator FP p := indicator_nonneg (fun _ _ => sq_nonneg _) p
    by_cases hψp : ψ p.1 = 0
    · simp only [W, hψp, ne_eq, not_true_eq_false, ite_false]
      simpa using add_nonneg hn1 hn2
    · obtain ⟨hδg, hg2⟩ := hAct p.1 hp.1 hψp
      have hGp : G p.2 < (1 / 32 : ℝ) * δ := hp.2.2
      have hs0 : p.1 ≠ 0 := fun h0 => by
        rw [h0, hgzero] at hδg
        linarith
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · have hmemM : p ∈ SM := ⟨hneg, hδg, hg2, hGp⟩
        have hnot : p ∉ SP := fun hp' => absurd hp'.1 (not_lt.2 hneg.le)
        simp only [W, ne_eq, hψp, not_false_eq_true, ite_true, hneg, indicator_of_mem hmemM,
          indicator_of_notMem hnot, add_zero, sq_abs, hFM]
        exact le_rfl
      · have hmemP : p ∈ SP := ⟨hpos, hδg, hg2, hGp⟩
        have hnot : p ∉ SM := fun hp' => absurd hp'.1 (not_lt.2 hpos.le)
        simp only [W, ne_eq, hψp, not_false_eq_true, ite_true, not_lt.2 hpos.le,
          indicator_of_mem hmemP, indicator_of_notMem hnot, zero_add, sub_zero, sq_abs, hFP,
          ite_false]
        exact le_rfl
  have hind1 : IntegrableOn (SM.indicator FM) (I ×ˢ T) :=
    chartLayerL2_integrableOn hJfin (hFMm.indicator hSMm) 1 fun p => by
      by_cases hp : p ∈ SM
      · simpa [indicator_of_mem hp] using hFMb p
      · simp [indicator_of_notMem hp]
  have hind2 : IntegrableOn (SP.indicator FP) (I ×ˢ T) :=
    chartLayerL2_integrableOn hJfin (hFPm.indicator hSPm) 1 fun p => by
      by_cases hp : p ∈ SP
      · simpa [indicator_of_mem hp] using hFPb p
      · simp [indicator_of_notMem hp]
  have hW2i : IntegrableOn (fun p => W p ^ 2) (I ×ˢ T) :=
    chartLayerL2_integrableOn hJfin (hWm.pow_const 2) 1 fun p => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hWb p)
  have hle : ∫ p in I ×ˢ T, W p ^ 2 ≤
      ∫ p in I ×ˢ T, (SM.indicator FM p + SP.indicator FP p) :=
    setIntegral_mono_on hW2i (hind1.add hind2) hJm hpt
  have hsplit : ∫ p in I ×ˢ T, (SM.indicator FM p + SP.indicator FP p) =
      (∫ p in I ×ˢ T ∩ SM, FM p) + ∫ p in I ×ˢ T ∩ SP, FP p := by
    rw [integral_add hind1 hind2, setIntegral_indicator hSMm, setIntegral_indicator hSPm]
  have hM : ∫ p in I ×ˢ T ∩ SM, FM p ≤ ∫ p in SM, FM p :=
    setIntegral_mono_set hFMi (ae_of_all _ fun p => sq_nonneg _)
      (ae_of_all _ fun _ hp => hp.2)
  have hP : ∫ p in I ×ˢ T ∩ SP, FP p ≤ ∫ p in SP, FP p :=
    setIntegral_mono_set hFPi (ae_of_all _ fun p => sq_nonneg _)
      (ae_of_all _ fun _ hp => hp.2)
  exact chartLayerL2_sqrt_add (setIntegral_nonneg hSMm fun p _ => sq_nonneg _)
    (setIntegral_nonneg hSPm fun p _ => sq_nonneg _)
    (hle.trans (hsplit.le.trans (add_le_add hM hP)))

end GKEK.Internal.Diffusive
