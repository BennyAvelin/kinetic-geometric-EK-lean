/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.BaseMultiplier
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial multipliers for thermal rescaling
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private def thermalSpatialCoordinates {d : ℕ} :
    (ℝ × GKEK.Phase d) ≃ᵐ ((ℝ × GKEK.Pos d) × GKEK.Pos d) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).toMeasurableEquiv).trans
      (MeasurableEquiv.prodAssoc.symm)

private theorem thermalSpatialCoordinates_measurePreserving {d : ℕ} :
    MeasurePreserving (thermalSpatialCoordinates (d := d)) volume volume := by
  have hphase : MeasurePreserving
      (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) volume volume :=
    WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hprod : MeasurePreserving
      (fun z : ℝ × GKEK.Phase d => (z.1, WithLp.ofLp z.2))
      volume (volume.prod (volume.prod volume)) := by
    change MeasurePreserving (fun z : ℝ × GKEK.Phase d => (z.1, WithLp.ofLp z.2))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Pos d × GKEK.Pos d)))
    exact MeasurePreserving.prod (MeasurePreserving.id volume) hphase
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : ℝ × (GKEK.Pos d × GKEK.Pos d) ≃ᵐ
        (ℝ × GKEK.Pos d) × GKEK.Pos d)
      (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      (measurePreserving_prodAssoc volume volume volume).symm
  have h := hassoc.comp hprod
  convert h using 1
  funext z
  rfl

@[simp] private theorem thermalSpatialCoordinates_symm_apply {d : ℕ}
    (x : (ℝ × GKEK.Pos d) × GKEK.Pos d) :
    (thermalSpatialCoordinates (d := d)).symm x =
      (x.1.1, GKEK.Phase.mk x.1.2 x.2) := by
  rcases x with ⟨⟨t, q⟩, p⟩
  rfl

private theorem thermalSpatialPartial_eq_gradP {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z = GKEK.gradP φ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) :=
          (inner_gradient_left (f := fun p : GKEK.Pos d =>
            φ (z.1, GKEK.Phase.mk z.2.q p)) (x := z.2.p)
              (y := EuclideanSpace.single i 1)).symm
    _ = gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem thermalSpatialBaseProjection_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (z.1, z.2.q)) := by
  have hqPhase : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    hqPhase.comp contDiff_snd
  exact contDiff_fst.prodMk hq

private theorem thermalSpatialMomentumSlice_contDiff {d : ℕ}
    (t : ℝ) (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => (t, GKEK.Phase.mk q p)) := by
  have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  exact contDiff_const.prodMk hp

private theorem thermalSpatialPosCoordinate_continuous {d : ℕ} (i : Fin d) :
    Continuous (fun v : GKEK.Pos d => v i) := by
  change Continuous (fun v : PiLp (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) => v i)
  exact PiLp.continuous_apply (p := (2 : ℝ≥0∞)) (β := fun _ : Fin d => ℝ) i

private theorem thermalSpatial_integrable_finset_sum {ι α : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have htail : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (by simp [hj])
      have hhead : Integrable (f i) μ := hf i (by simp [hi])
      have hadd := hhead.add (ih htail)
      convert hadd using 1
      ext x
      simp [Finset.sum_insert, hi]

private theorem thermalSpatial_integral_finset_sum {ι α : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have htail : ∀ j ∈ s, Integrable (f j) μ := fun j hj => hf j (by simp [hj])
      calc
        (∫ x, ∑ j ∈ insert i s, f j x ∂μ) =
            ∫ x, (f i x + ∑ j ∈ s, f j x) ∂μ := by
              congr 1
              ext x
              simp [Finset.sum_insert, hi]
        _ = (∫ x, f i x ∂μ) + ∫ x, ∑ j ∈ s, f j x ∂μ :=
          integral_add (hf i (by simp [hi])) (thermalSpatial_integrable_finset_sum s f htail)
        _ = (∫ x, f i x ∂μ) + ∑ j ∈ s, ∫ x, f j x ∂μ := by rw [ih htail]
        _ = ∑ j ∈ insert i s, ∫ x, f j x ∂μ := by simp [Finset.sum_insert, hi]

private theorem thermal_weak_momentum_spatial_multiplier_component {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn O u G)
    (a : ℝ × GKEK.Pos d → GKEK.Pos d) (ha : Measurable a)
    (ha_bound : GKEK.LocallyEssentiallyBoundedOn volume O
      (fun z => ‖a (z.1, z.2.q)‖))
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφO : tsupport φ ⊆ O) (i : Fin d) :
    IntegrableOn (fun z => u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i)) O volume ∧
    IntegrableOn (fun z => G z i * (a (z.1, z.2.q) i * φ z)) O volume ∧
    (∫ z in O, u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i) ∂volume) =
      -(∫ z in O, G z i * (a (z.1, z.2.q) i * φ z) ∂volume) := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  let μK : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  let D : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    u z * GKEK.gradP φ z i + G z i * φ z
  let aCoord : (ℝ × GKEK.Phase d) → ℝ := fun z => a (z.1, z.2.q) i
  have hKcompact : IsCompact K := hφ.2.isCompact
  have hKO : K ⊆ O := hφO
  have huK : MemLp u (2 : ℝ≥0∞) μK := hweak.2.2.1 K hKcompact hKO
  have hGK : MemLp G (2 : ℝ≥0∞) μK := hweak.2.2.2.1 K hKcompact hKO
  rcases thermal_test_derivatives φ hφ.1 with ⟨_, _, hGrad, _⟩
  have hPosCoordCont := thermalSpatialPosCoordinate_continuous i
  have hGradCoordCont : Continuous (fun z => GKEK.gradP φ z i) :=
    hPosCoordCont.comp hGrad.1.continuous
  have hGradCoordSupport : Function.support (fun z => GKEK.gradP φ z i) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hzK
    by_contra hzcoord
    have hzvec : GKEK.gradP φ z ≠ 0 := by
      intro hzzero
      apply hzcoord
      simp [hzzero]
    exact hzK (hGrad.2 (subset_tsupport _ (Function.mem_support.mpr hzvec)))
  have hGradCoordCompact : HasCompactSupport (fun z => GKEK.gradP φ z i) :=
    HasCompactSupport.of_support_subset_isCompact hKcompact hGradCoordSupport
  have hGradCoordTop : MemLp (fun z => GKEK.gradP φ z i) ∞ volume :=
    hGradCoordCont.memLp_top_of_hasCompactSupport hGradCoordCompact volume
  have hGradCoordKTop : MemLp (fun z => GKEK.gradP φ z i) ∞ μK :=
    hGradCoordTop.restrict K
  have hφTop : MemLp φ ∞ volume := hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2 volume
  have hφKTop : MemLp φ ∞ μK := hφTop.restrict K
  have haKTop : MemLp (fun z => ‖a (z.1, z.2.q)‖) ∞ μK :=
    ha_bound K hKcompact hKO
  have haCoordMeas : Measurable aCoord := by
    exact hPosCoordCont.measurable.comp
      (ha.comp thermalSpatialBaseProjection_contDiff.continuous.measurable)
  have haCoordKTop : MemLp aCoord ∞ μK := by
    apply haKTop.of_le haCoordMeas.aestronglyMeasurable
    filter_upwards with z
    calc
      ‖aCoord z‖ = ‖a (z.1, z.2.q) i‖ := rfl
      _ ≤ ‖a (z.1, z.2.q)‖ := PiLp.norm_apply_le (a (z.1, z.2.q)) i
      _ = ‖‖a (z.1, z.2.q)‖‖ := by simp
  have hGCoordMeas : AEStronglyMeasurable (fun z => G z i) μK := by
    exact hPosCoordCont.comp_aestronglyMeasurable hGK.aestronglyMeasurable
  have hGCoordK2 : MemLp (fun z => G z i) (2 : ℝ≥0∞) μK := by
    apply hGK.of_le hGCoordMeas
    filter_upwards with z
    exact PiLp.norm_apply_le (G z) i
  have hTermU : MemLp (fun z => u z * GKEK.gradP φ z i) (2 : ℝ≥0∞) μK :=
    huK.mul hGradCoordKTop
  have hTermG : MemLp (fun z => G z i * φ z) (2 : ℝ≥0∞) μK :=
    hGCoordK2.mul hφKTop
  have hDK2 : MemLp D (2 : ℝ≥0∞) μK := by
    exact hTermU.add hTermG
  let instThermalSpatialMultiplierFiniteCompact : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hKcompact.measure_lt_top
  have hDK1 : MemLp D 1 μK := hDK2.mono_exponent (by norm_num)
  have hDKint : Integrable D μK := memLp_one_iff_integrable.mp hDK1
  have hφzero : ∀ z, z ∉ K → φ z = 0 := by
    intro z hz
    by_contra hzφ
    exact hz (subset_tsupport φ (Function.mem_support.mpr hzφ))
  have hGradzero : ∀ z, z ∉ K → GKEK.gradP φ z i = 0 := by
    intro z hz
    by_contra hzφ
    have hzVec : GKEK.gradP φ z ≠ 0 := by
      intro hz0
      apply hzφ
      simp [hz0]
    exact hz (hGrad.2 (subset_tsupport _ (Function.mem_support.mpr hzVec)))
  have hDzero : ∀ z, z ∉ K → D z = 0 := by
    intro z hz
    simp [D, hφzero z hz, hGradzero z hz]
  have hDsupport : Function.support D ⊆ K :=
    Function.support_subset_iff'.mpr hDzero
  have hDint : Integrable D volume :=
    (integrableOn_iff_integrable_of_support_subset hDsupport).mp hDKint
  have haDKint : Integrable (fun z => aCoord z * D z) μK :=
    haCoordKTop.integrable_mul hDK1
  have haDsupport : Function.support (fun z => aCoord z * D z) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    rw [hDzero z hz, mul_zero]
  have haDint : Integrable (fun z => aCoord z * D z) volume :=
    (integrableOn_iff_integrable_of_support_subset haDsupport).mp haDKint
  let e : (ℝ × GKEK.Phase d) ≃ᵐ ((ℝ × GKEK.Pos d) × GKEK.Pos d) :=
    thermalSpatialCoordinates
  let f : ((ℝ × GKEK.Pos d) × GKEK.Pos d) → ℝ := fun x => D (e.symm x)
  have hFint : Integrable f volume := by
    have h := (memLp_one_iff_integrable.mpr hDint).comp_measurePreserving
      thermalSpatialCoordinates_measurePreserving.symm
    have hf : MemLp f 1 volume := by
      change MemLp (D ∘ e.symm) 1 volume
      simpa only [Function.comp_apply] using h
    exact memLp_one_iff_integrable.mp hf
  have hFprod : Integrable f
      ((volume : Measure (ℝ × GKEK.Pos d)).prod (volume : Measure (GKEK.Pos d))) := by
    simpa only [Measure.volume_eq_prod] using hFint
  have haFint : Integrable (fun x => a x.1 i * f x) volume := by
    have h := (memLp_one_iff_integrable.mpr haDint).comp_measurePreserving
      thermalSpatialCoordinates_measurePreserving.symm
    have hprodLp : MemLp (fun x => a x.1 i * f x) 1 volume := by
      have hfun : (fun x => a x.1 i * f x) =
          (fun x => aCoord (e.symm x) * D (e.symm x)) := by
        funext x
        change a x.1 i * D (thermalSpatialCoordinates.symm x) =
          a ((thermalSpatialCoordinates.symm x).1,
            (thermalSpatialCoordinates.symm x).2.q) i * D (thermalSpatialCoordinates.symm x)
        congr 1
      rw [hfun]
      change MemLp ((fun z => aCoord z * D z) ∘ e.symm) 1 volume
      exact h
    exact memLp_one_iff_integrable.mp hprodLp
  have haFprod : Integrable (fun x => a x.1 i * f x)
      ((volume : Measure (ℝ × GKEK.Pos d)).prod (volume : Measure (GKEK.Pos d))) := by
    simpa only [Measure.volume_eq_prod] using haFint
  have hzero : ∀ b : ℝ × GKEK.Pos d → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ x, b x.1 * f x ∂((volume : Measure (ℝ × GKEK.Pos d)).prod volume)) = 0 := by
    intro b hb hbc
    let bLift : (ℝ × GKEK.Phase d) → ℝ := fun z => b (z.1, z.2.q)
    have hbLiftSmooth : ContDiff ℝ ∞ bLift :=
      hb.comp thermalSpatialBaseProjection_contDiff
    have hbLiftCont : Continuous bLift := hbLiftSmooth.continuous
    obtain ⟨C, hC⟩ := hb.continuous.bounded_above_of_compact_support hbc
    have hbLiftKTop : MemLp bLift ∞ μK := by
      apply memLp_top_of_bound hbLiftCont.aestronglyMeasurable C
      exact Filter.Eventually.of_forall fun z => hC (z.1, z.2.q)
    have hbGradTop : MemLp (fun z => bLift z * GKEK.gradP φ z i) ∞ μK :=
      hbLiftKTop.mul hGradCoordKTop
    have hbPhiTop : MemLp (fun z => bLift z * φ z) ∞ μK :=
      hbLiftKTop.mul hφKTop
    have huTerm2 : MemLp (fun z => u z * (bLift z * GKEK.gradP φ z i))
        (2 : ℝ≥0∞) μK := huK.mul hbGradTop
    have huTermK : Integrable (fun z => u z * (bLift z * GKEK.gradP φ z i)) μK :=
      memLp_one_iff_integrable.mp (huTerm2.mono_exponent (by norm_num))
    have hGTerm2 : MemLp (fun z => G z i * (bLift z * φ z))
        (2 : ℝ≥0∞) μK := hGCoordK2.mul hbPhiTop
    have hGTermK : Integrable (fun z => G z i * (bLift z * φ z)) μK :=
      memLp_one_iff_integrable.mp (hGTerm2.mono_exponent (by norm_num))
    have huTermSupport : Function.support
        (fun z => u z * (bLift z * GKEK.gradP φ z i)) ⊆ K := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      rw [hGradzero z hz, mul_zero, mul_zero]
    have hGTermSupport : Function.support
        (fun z => G z i * (bLift z * φ z)) ⊆ K := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      rw [hφzero z hz, mul_zero, mul_zero]
    have huTerm : Integrable
        (fun z => u z * (bLift z * GKEK.gradP φ z i)) volume :=
      (integrableOn_iff_integrable_of_support_subset huTermSupport).mp huTermK
    have hGTerm : Integrable
        (fun z => G z i * (bLift z * φ z)) volume :=
      (integrableOn_iff_integrable_of_support_subset hGTermSupport).mp hGTermK
    have hbD : Integrable (fun z => bLift z * D z) volume := by
      have hK : Integrable (fun z => bLift z * D z) μK := hbLiftKTop.integrable_mul hDK1
      have hs : Function.support (fun z => bLift z * D z) ⊆ K := by
        apply Function.support_subset_iff'.mpr
        intro z hz
        rw [hDzero z hz, mul_zero]
      exact (integrableOn_iff_integrable_of_support_subset hs).mp hK
    have htest : GKEK.IsSmoothCompactTimePhaseTest (fun z => bLift z * φ z) := by
      exact ⟨hbLiftSmooth.mul hφ.1, hφ.2.mul_left⟩
    have htestSupport : tsupport (fun z => bLift z * φ z) ⊆ O :=
      (tsupport_mul_subset_right).trans hφO
    have hpartialMul (z : ℝ × GKEK.Phase d) :
        GKEK.spacetimeMomentumPartial (fun y => bLift y * φ y) i z =
          bLift z * GKEK.spacetimeMomentumPartial φ i z := by
      unfold GKEK.spacetimeMomentumPartial
      change fderiv ℝ
          (fun p : GKEK.Pos d =>
            bLift (z.1, GKEK.Phase.mk z.2.q p) *
              φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1) = _
      have hsliceCD : ContDiff ℝ ∞
          (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) :=
        hφ.1.comp (thermalSpatialMomentumSlice_contDiff z.1 z.2.q)
      have hslice : DifferentiableAt ℝ
          (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p :=
        (hsliceCD.differentiable (by simp)) z.2.p
      have hbconst : ∀ p : GKEK.Pos d,
          bLift (z.1, GKEK.Phase.mk z.2.q p) = bLift z := by
        intro p
        simp [bLift, GKEK.Phase.q, GKEK.Phase.mk]
      have hfun :
          (fun p : GKEK.Pos d =>
            bLift (z.1, GKEK.Phase.mk z.2.q p) *
              φ (z.1, GKEK.Phase.mk z.2.q p)) =
          (fun p => bLift z * φ (z.1, GKEK.Phase.mk z.2.q p)) := by
        funext p
        rw [hbconst]
      rw [hfun, fderiv_const_mul hslice (bLift z)]
      simp [smul_eq_mul]
    have hweakTest := hweak.2.2.2.2 (fun z => bLift z * φ z) htest htestSupport i
    have hweakTest' :
        (∫ z in O, u z * (bLift z * GKEK.gradP φ z i) ∂volume) =
          -(∫ z in O, G z i * (bLift z * φ z) ∂volume) := by
      simpa [hpartialMul, thermalSpatialPartial_eq_gradP] using hweakTest
    have hzeroO : (∫ z in O, bLift z * D z ∂volume) = 0 := by
      calc
        (∫ z in O, bLift z * D z ∂volume) =
            ∫ z in O,
              (u z * (bLift z * GKEK.gradP φ z i) + G z i * (bLift z * φ z)) ∂volume := by
                congr 1
                funext z
                simp [D]
                ring
        _ = (∫ z in O, u z * (bLift z * GKEK.gradP φ z i) ∂volume) +
              (∫ z in O, G z i * (bLift z * φ z) ∂volume) :=
                integral_add huTerm.integrableOn hGTerm.integrableOn
        _ = 0 := by rw [hweakTest']; ring
    have hbGlobalZero : (∫ z, bLift z * D z ∂volume) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := O)]
      · exact hzeroO
      · intro z hzO
        have hzK : z ∉ K := fun hz => hzO (hKO hz)
        simp [D, hφzero z hzK, hGradzero z hzK]
    have htrans := (thermalSpatialCoordinates_measurePreserving).integral_comp
      e.measurableEmbedding (fun x => b x.1 * f x)
    have hEq : (∫ z, bLift z * D z ∂volume) = (∫ x, b x.1 * f x ∂volume) := by
      calc
        _ = ∫ z, (fun x => b x.1 * f x) (e z) ∂volume := by
          congr 1
        _ = ∫ x, b x.1 * f x ∂volume := htrans
    have hprodZero : (∫ x, b x.1 * f x ∂volume) = 0 := by
      rw [← hEq]
      exact hbGlobalZero
    simpa only [Measure.volume_eq_prod] using hprodZero
  have hmult := integral_prod_mul_base_eq_zero f hFprod (fun x => a x i) haFprod hzero
  have htransA := (thermalSpatialCoordinates_measurePreserving).integral_comp
    e.measurableEmbedding (fun x => a x.1 i * f x)
  have hglobalZero : (∫ z, aCoord z * D z ∂volume) = 0 := by
    calc
      _ = ∫ x, a x.1 i * f x ∂volume := by
        calc
          _ = ∫ z, (fun x => a x.1 i * f x) (e z) ∂volume := by
            congr 1
          _ = ∫ x, a x.1 i * f x ∂volume := htransA
      _ = 0 := hmult
  have hglobalToO : (∫ z in O, aCoord z * D z ∂volume) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := O)]
    · exact hglobalZero
    · intro z hzO
      have hzK : z ∉ K := fun hz => hzO (hKO hz)
      simp [D, hφzero z hzK, hGradzero z hzK]
  have hUA : Integrable (fun z => u z * (aCoord z * GKEK.gradP φ z i)) volume := by
    have htopK : MemLp (fun z => aCoord z * GKEK.gradP φ z i) ∞ μK :=
      haCoordKTop.mul hGradCoordKTop
    have hprodK : MemLp (fun z => u z * (aCoord z * GKEK.gradP φ z i))
        (2 : ℝ≥0∞) μK := huK.mul htopK
    have hintK := memLp_one_iff_integrable.mp (hprodK.mono_exponent (by norm_num))
    have hs : Function.support
        (fun z => u z * (aCoord z * GKEK.gradP φ z i)) ⊆ K := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      rw [hGradzero z hz, mul_zero, mul_zero]
    exact (integrableOn_iff_integrable_of_support_subset hs).mp hintK
  have hGA : Integrable (fun z => G z i * (aCoord z * φ z)) volume := by
    have htopK : MemLp (fun z => aCoord z * φ z) ∞ μK := haCoordKTop.mul hφKTop
    have hprodK : MemLp (fun z => G z i * (aCoord z * φ z)) (2 : ℝ≥0∞) μK :=
      hGCoordK2.mul htopK
    have hintK := memLp_one_iff_integrable.mp (hprodK.mono_exponent (by norm_num))
    have hs : Function.support (fun z => G z i * (aCoord z * φ z)) ⊆ K := by
      apply Function.support_subset_iff'.mpr
      intro z hz
      rw [hφzero z hz, mul_zero, mul_zero]
    exact (integrableOn_iff_integrable_of_support_subset hs).mp hintK
  have hcomponentO :
      (∫ z in O, u z * (aCoord z * GKEK.gradP φ z i) ∂volume) =
        -(∫ z in O, G z i * (aCoord z * φ z) ∂volume) := by
    have hz : (∫ z in O,
        (u z * (aCoord z * GKEK.gradP φ z i) + G z i * (aCoord z * φ z)) ∂volume) = 0 := by
      calc
        _ = ∫ z in O, aCoord z * D z ∂volume := by
          congr 1
          funext z
          simp [D]
          ring
        _ = 0 := hglobalToO
    rw [integral_add hUA.integrableOn hGA.integrableOn] at hz
    linarith
  refine ⟨hUA.integrableOn, hGA.integrableOn, ?_⟩
  exact hcomponentO

/-- **A step in the proof of equation (eq:thermal-rescaled)** (the weak-gradient test convention is
in `Foundations/MomentumSobolev.lean`). The momentum weak derivative identity remains valid after
multiplication by a measurable, locally essentially bounded coefficient that depends on time and
position. -/
theorem thermal_weak_momentum_spatial_multiplier {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn O u G)
    (a : ℝ × GKEK.Pos d → GKEK.Pos d) (ha : Measurable a)
    (ha_bound : GKEK.LocallyEssentiallyBoundedOn volume O
      (fun z => ‖a (z.1, z.2.q)‖))
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφO : tsupport φ ⊆ O) :
    (∫ z in O, u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) ∂volume) =
      -(∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume) := by
  classical
  let hcomp (i : Fin d) :=
    thermal_weak_momentum_spatial_multiplier_component O u G hweak a ha ha_bound φ hφ hφO i
  have hleftInt (i : Fin d) :
      Integrable (fun z => u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i))
        (volume.restrict O) := (hcomp i).1
  have hrightInt (i : Fin d) :
      Integrable (fun z => G z i * (a (z.1, z.2.q) i * φ z))
        (volume.restrict O) := (hcomp i).2.1
  have hleft_repr (z : ℝ × GKEK.Phase d) :
      u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) =
        ∑ i : Fin d, u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i) := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    rw [Finset.mul_sum]
  have hright_repr (z : ℝ × GKEK.Phase d) :
      inner ℝ (a (z.1, z.2.q)) (G z) * φ z =
        ∑ i : Fin d, G z i * (a (z.1, z.2.q) i * φ z) := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hleftSum :
      (∫ z in O, u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) ∂volume) =
        ∑ i : Fin d, ∫ z in O, u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i) ∂volume := by
    calc
      _ = ∫ z in O, ∑ i : Fin d,
          u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            exact hleft_repr z
      _ = _ := by
        simpa using thermalSpatial_integral_finset_sum
          (Finset.univ : Finset (Fin d))
          (fun i z => u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i))
          (by intro i hi; exact hleftInt i)
  have hrightSum :
      (∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume) =
        ∑ i : Fin d, ∫ z in O, G z i * (a (z.1, z.2.q) i * φ z) ∂volume := by
    calc
      _ = ∫ z in O, ∑ i : Fin d,
          G z i * (a (z.1, z.2.q) i * φ z) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            exact hright_repr z
      _ = _ := by
        simpa using thermalSpatial_integral_finset_sum
          (Finset.univ : Finset (Fin d))
          (fun i z => G z i * (a (z.1, z.2.q) i * φ z))
          (by intro i hi; exact hrightInt i)
  calc
    (∫ z in O, u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) ∂volume) =
        ∑ i : Fin d, ∫ z in O,
          u z * (a (z.1, z.2.q) i * GKEK.gradP φ z i) ∂volume := hleftSum
    _ = ∑ i : Fin d, -(∫ z in O,
          G z i * (a (z.1, z.2.q) i * φ z) ∂volume) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hcomp i).2.2
    _ = -(∑ i : Fin d, ∫ z in O,
          G z i * (a (z.1, z.2.q) i * φ z) ∂volume) := by simp
    _ = -(∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume) := by
          rw [← hrightSum]

end GKEK.Internal.Wells

end
