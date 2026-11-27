/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRep
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShortLong

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.SchurTest

/-! # Whole-space position-translation estimate -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Regularity

private theorem continuousPhaseMkTransl {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (WithLp.toLp 2)
  exact WithLp.prod_continuous_toLp 2 _ _

private theorem continuousPhaseQTransl {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous ((WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) · |>.1)
  exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

private theorem continuousPhasePTransl {d : ℕ} :
    Continuous (GKEK.Phase.p (d := d)) := by
  change Continuous ((WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) · |>.2)
  exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)

private theorem continuousKolmogorovMulTransl {d : ℕ} :
    Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul x.1 x.2) := by
  have ht : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.1 + x.2.1) := by fun_prop
  have hq : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) :=
    ((continuousPhaseQTransl.comp (continuous_snd.comp continuous_fst)).add
      (continuousPhaseQTransl.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_fst.comp continuous_snd).smul
        (continuousPhasePTransl.comp (continuous_snd.comp continuous_fst)))
  have hp : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.p + x.2.2.p) :=
    (continuousPhasePTransl.comp (continuous_snd.comp continuous_fst)).add
      (continuousPhasePTransl.comp (continuous_snd.comp continuous_snd))
  have hphase : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)) := continuousPhaseMkTransl.comp (hq.prodMk hp)
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (x.1.1 + x.2.1,
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)))
  exact ht.prodMk hphase

private theorem continuousKolmogorovInvTransl {d : ℕ} :
    Continuous (GKEK.kolmogorovInv (d := d)) := by
  have ht : Continuous (fun z : ℝ × GKEK.Phase d => -z.1) := by fun_prop
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => -z.2.q + z.1 • z.2.p) :=
    (continuousPhaseQTransl.comp continuous_snd).neg.add
      (continuous_fst.smul (continuousPhasePTransl.comp continuous_snd))
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => -z.2.p) :=
    (continuousPhasePTransl.comp continuous_snd).neg
  have hphase : Continuous (fun z : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p)) :=
    continuousPhaseMkTransl.comp (hq.prodMk hp)
  change Continuous (fun z : ℝ × GKEK.Phase d =>
    (-z.1, GKEK.Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p)))
  exact ht.prodMk hphase

private theorem measurableKolmogorovInvMulTransl {d : ℕ} :
    Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) := by
  exact (continuousKolmogorovMulTransl.comp
    ((continuousKolmogorovInvTransl.comp continuous_snd).prodMk continuous_fst)).measurable

private theorem scalarConvolutionIntegrableTransl {d : ℕ}
    (k h : ℝ × GKEK.Phase d → ℝ) (hk : Measurable k)
    (hki : Integrable k) (hhi : Integrable h) :
    Integrable (fun z => ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) := by
  classical
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖h z‖ₑ
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) := measurableKolmogorovInvMulTransl
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g volume := hhi.aestronglyMeasurable.eNorm
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤ B
    simpa [B] using ((GKEK.Internal.Regularity.fubiniInv
      (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z').le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂volume ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := volume) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume) ≤ B * H := by
    simpa [K, g, B, H] using hSchur
  have hcMeas : AEStronglyMeasurable c volume := by
    have hprod : AEStronglyMeasurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) * h p.2)
        (volume.prod volume) := by
      exact (hk.comp hmap).aestronglyMeasurable.mul
        (hhi.aestronglyMeasurable.comp_snd)
    change AEStronglyMeasurable (fun z => ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) volume
    exact hprod.integral_prod_right'
  have hpoint : ∀ z, ‖c z‖ₑ ≤ ∫⁻ z', K z z' * g z' ∂volume := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z',
          ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z'‖ₑ ∂volume :=
        eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ z', K z z' * g z' ∂volume := by simp [K, g, eNorm_mul]
  have hcBound : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ B * H := by
    calc
      (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ ∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume :=
        lintegral_mono fun z => hpoint z
      _ ≤ B * H := hSchur'
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hHlt : H < ⊤ := hasFiniteIntegral_iff_eNorm.mp hhi.hasFiniteIntegral
  have hProdlt : B * H < ⊤ := ENNReal.mul_lt_top hBlt hHlt
  refine ⟨hcMeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact lt_of_le_of_lt hcBound hProdlt

private theorem vectorConvolutionIntegrableTransl {d : ℕ}
    (k h : ℝ × GKEK.Phase d → GKEK.Pos d) (hk : Measurable k)
    (hki : Integrable k) (hhi : Integrable h) :
    Integrable (fun z => ∫ z', inner ℝ
      (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume) := by
  classical
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖h z‖ₑ
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) := measurableKolmogorovInvMulTransl
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g volume := hhi.aestronglyMeasurable.eNorm
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤ B
    simpa [B] using ((GKEK.Internal.Regularity.fubiniInv
      (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z').le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂volume ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := volume) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume) ≤ B * H := by
    simpa [K, g, B, H] using hSchur
  have hcMeas : AEStronglyMeasurable c volume := by
    have hprod : AEStronglyMeasurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)) (h p.2))
        (volume.prod volume) := by
      exact continuous_inner.comp_aestronglyMeasurable
        ((hk.comp hmap).aestronglyMeasurable.prodMk (hhi.aestronglyMeasurable.comp_snd))
    change AEStronglyMeasurable (fun z => ∫ z',
      inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume) volume
    exact hprod.integral_prod_right'
  have hpoint : ∀ z, ‖c z‖ₑ ≤ ∫⁻ z', K z z' * g z' ∂volume := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z',
          ‖inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z')‖ₑ ∂volume :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z', K z z' * g z' ∂volume := by
        apply lintegral_mono
        intro z'
        dsimp [K, g]
        exact eNorm_inner_le_eNorm _ _
  have hcBound : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ B * H := by
    calc
      (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ ∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume :=
        lintegral_mono fun z => hpoint z
      _ ≤ B * H := hSchur'
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hHlt : H < ⊤ := hasFiniteIntegral_iff_eNorm.mp hhi.hasFiniteIntegral
  have hProdlt : B * H < ⊤ := ENNReal.mul_lt_top hBlt hHlt
  refine ⟨hcMeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact lt_of_le_of_lt hcBound hProdlt

private theorem measureConvolutionIntegrableTransl {d : ℕ}
    (k : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    [IsFiniteMeasure m] (hk : Measurable k) (hki : Integrable k) :
    Integrable (fun z => ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) := by
  classical
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun _ => 1
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) := measurableKolmogorovInvMulTransl
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g m := measurable_const.aemeasurable
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂m, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤ B
    simpa [B] using ((GKEK.Internal.Regularity.fubiniInv
      (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z').le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂m ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := m) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' ∂m ∂volume) ≤ B * m Set.univ := by
    simpa [K, g, B] using hSchur
  have hcMeas : AEStronglyMeasurable c volume := by
    have hprod : AEStronglyMeasurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)) (volume.prod m) :=
      (hk.comp hmap).aestronglyMeasurable
    change AEStronglyMeasurable (fun z => ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) volume
    exact hprod.integral_prod_right'
  have hpoint : ∀ z, ‖c z‖ₑ ≤ ∫⁻ z', K z z' ∂m := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z',
          ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂m :=
        eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ z', K z z' ∂m := by simp [K]
  have hcBound : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ B * m Set.univ := by
    calc
      (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ ∫⁻ z, ∫⁻ z', K z z' ∂m ∂volume :=
        lintegral_mono fun z => hpoint z
      _ ≤ B * m Set.univ := hSchur'
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hmlt : m Set.univ < ⊤ := measure_lt_top m Set.univ
  refine ⟨hcMeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact lt_of_le_of_lt hcBound (ENNReal.mul_lt_top hBlt hmlt)

private theorem integralLeSetIntegralSupportedTransl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (hs : MeasurableSet s) (f g : α → ℝ)
    (_hfNonneg : ∀ x, 0 ≤ f x) (hgNonneg : ∀ x, 0 ≤ g x)
    (hfzero : ∀ x, x ∉ s → f x = 0)
    (hfg : ∀ x ∈ s, f x ≤ g x) (hgOn : IntegrableOn g s μ) :
    ∫ x, f x ∂μ ≤ ∫ x in s, g x ∂μ := by
  have hgI : Integrable (s.indicator g) μ := hgOn.integrable_indicator hs
  by_cases hfI : Integrable f μ
  · calc
      ∫ x, f x ∂μ ≤ ∫ x, s.indicator g x ∂μ := by
        apply integral_mono_ae hfI hgI
        filter_upwards with x
        by_cases hx : x ∈ s
        · simpa [Set.indicator_of_mem hx] using hfg x hx
        · simp [Set.indicator_of_notMem hx, hfzero x hx]
      _ = ∫ x in s, g x ∂μ := integral_indicator hs
  · rw [integral_undef hfI]
    exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ hgNonneg)

private theorem kolmogorovInvInvolutiveTransl {d : ℕ} (z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovInv (GKEK.kolmogorovInv z) = z := by
  rcases z with ⟨t, x⟩
  change GKEK.kolmogorovInv (-t, GKEK.Phase.mk (-x.q + t • x.p) (-x.p)) = (t, x)
  simp [GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  abel

private theorem kolmogorovMulLeftMeasurePreservingTransl {d : ℕ}
    (b : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z)
      volume volume := by
  classical
  let k : ℝ × GKEK.Phase d → ℝ≥0∞ := fun _ => 0
  have hk : Measurable k := measurable_const
  have hgroup := GKEK.Internal.Regularity.group (d := d) b k k hk hk
    (fun _ => (0 : ℝ)) (by fun_prop)
  rcases hgroup with ⟨hjac, _, _⟩
  rcases hjac with ⟨_, _, _, hleft, _, _, _⟩
  have hf : Measurable (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z) :=
    hleft.continuous.measurable
  refine ⟨hf, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  let k' : ℝ × GKEK.Phase d → ℝ≥0∞ := s.indicator fun _ => 1
  have hk' : Measurable k' := measurable_const.indicator hs
  have hchange := (GKEK.Internal.Regularity.fubiniInv
    (d := d) k' hk').1 (GKEK.kolmogorovInv b)
  have hpreimage :
      (fun z : ℝ × GKEK.Phase d => k' (GKEK.kolmogorovMul b z)) =
        ((fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z) ⁻¹' s).indicator
          (fun _ => (1 : ℝ≥0∞)) := by
    funext z
    simp [k', Set.indicator]
  have hleftInt :
      (∫⁻ z, k' (GKEK.kolmogorovMul b z) ∂volume) =
        volume ((fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z) ⁻¹' s) := by
    rw [hpreimage, lintegral_indicator (hs.preimage hf)]
    simp
  have hrightInt : (∫⁻ z, k' z ∂volume) = volume s := by simp [k', hs]
  rw [kolmogorovInvInvolutiveTransl b] at hchange
  rw [hleftInt, hrightInt] at hchange
  exact hchange

private def positionTranslateTransl {d : ℕ} (a : GKEK.Pos d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)

private theorem positionTranslateMeasurePreservingTransl {d : ℕ} (a : GKEK.Pos d) :
    MeasurePreserving (positionTranslateTransl a) volume volume := by
  have hmap : positionTranslateTransl a =
      fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul (0, GKEK.Phase.mk a 0) z := by
    funext z
    simp [positionTranslateTransl, GKEK.kolmogorovMul, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
    abel
  rw [hmap]
  exact kolmogorovMulLeftMeasurePreservingTransl (0, GKEK.Phase.mk a 0)

private lemma l1Norm_eq_eLpNormToRealTransl {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × GKEK.Phase d → E}
    (hf : Integrable f) :
    ∫ z, ‖f z‖ ∂volume = (eLpNorm f 1 volume).toReal := by
  rw [integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-! The whole-space translation estimate. -/

set_option maxHeartbeats 1000000 in
-- The nested convolution and restricted-integral reductions in this estimate exceed the default
-- heartbeat budget.
/-- Whole-space position translation estimate (the whole-space translation estimate). -/
theorem wholeSpaceTranslationEstimate {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ τ₀ : ℝ, 1 ≤ τ₀ →
      ∀ (f : ℝ × GKEK.Phase d → ℝ)
        (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
        (F₂ : ℝ × GKEK.Phase d → ℝ)
        (m : Measure (ℝ × GKEK.Phase d)) [hfinite : IsFiniteMeasure m],
        Integrable f → Integrable F₁ → Integrable F₂ →
        HasCompactSupport f → HasCompactSupport F₁ → HasCompactSupport F₂ →
        IsCompact m.support →
        (∀ z ∈ Function.support F₁, -τ₀ < z.1 ∧ z.1 ≤ 0) →
        (∀ z ∈ Function.support F₂, -τ₀ < z.1 ∧ z.1 ≤ 0) →
        (∀ z ∈ m.support, -τ₀ < z.1 ∧ z.1 ≤ 0) →
        (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
          ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
            -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
              ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m) →
        ∀ a : GKEK.Pos d, ‖a‖ ≤ 1 →
          ∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0},
            |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z| ∂volume ≤
            C * Real.rpow ‖a‖ (1 / 3 : ℝ) *
              ((eLpNorm F₁ 1 volume).toReal + (eLpNorm F₂ 1 volume).toReal +
                (m Set.univ).toReal) := by
  classical
  obtain ⟨Cker, hCker, hkernelBounds⟩ :=
    GKEK.Internal.Regularity.translationKernelShortLong (d := d)
  let C : ℝ := 4 + 4 * Cker
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro τ₀ hτ₀ f F₁ F₂ m hfinite hf hF₁ hF₂ hcf hcF₁ hcF₂ hcm
    hF₁support hF₂support hmsupport heq a ha
  by_cases ha0 : a = 0
  · subst a
    have hzero : ∀ z : ℝ × GKEK.Phase d,
        f (z.1, GKEK.Phase.mk z.2.q z.2.p) - f z = 0 := by
      intro z
      have hz : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective 2
        simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.ofLp_toLp]
      rw [hz]
      simp
    simp [hzero]
  have hxpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hx1 : ‖a‖ ≤ 1 := ha
  let ε : ℝ := Real.rpow ‖a‖ (2 / 3 : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos hxpos _
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    calc
      Real.rpow ‖a‖ (2 / 3 : ℝ) ≤ Real.rpow 1 (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) hx1 (by norm_num)
      _ = 1 := by simp
  let χ : ℝ → ℝ := fun t => 1 - Real.smoothTransition (t - 1)
  have hχsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχone : ∀ t, t ≤ 1 → χ t = 1 := by
    intro t ht
    simp [χ, Real.smoothTransition.zero_of_nonpos, sub_nonpos.mpr ht]
  have hχzero : ∀ t, 2 ≤ t → χ t = 0 := by
    intro t ht
    have h : 1 ≤ t - 1 := by linarith
    simp [χ, Real.smoothTransition.one_of_one_le h]
  have hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := by
    intro t
    constructor
    · dsimp [χ]
      linarith [Real.smoothTransition.le_one (t - 1)]
    · dsimp [χ]
      linarith [Real.smoothTransition.nonneg (t - 1)]
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let Gτ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ₀ then G z else 0
  let k₁τ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ₀ then k₁ z else 0
  let Gshort : ℝ × GKEK.Phase d → ℝ := fun z => χ (z.1 / ε) * Gτ z
  let Glong : ℝ × GKEK.Phase d → ℝ := fun z => (1 - χ (z.1 / ε)) * Gτ z
  let k₁short : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => χ (z.1 / ε) • k₁τ z
  let k₁long : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => (1 - χ (z.1 / ε)) • k₁τ z
  let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  let Ishort : Set (ℝ × GKEK.Phase d) :=
    {z | 0 < z.1 ∧ z.1 ≤ min (2 * ε) τ₀}
  let Ilong : Set (ℝ × GKEK.Phase d) := {z | ε ≤ z.1 ∧ z.1 ≤ τ₀}
  let convG : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun h z =>
    ∫ z', Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  let convK₁ : (ℝ × GKEK.Phase d → GKEK.Pos d) → ℝ × GKEK.Phase d → ℝ := fun F z =>
    ∫ z', inner ℝ (k₁τ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
  let convM : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  let shift : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := positionTranslateTransl a
  let shifted : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun u z => u (shift z)
  let repG : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun h z =>
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  let repK₁ : (ℝ × GKEK.Phase d → GKEK.Pos d) → ℝ × GKEK.Phase d → ℝ := fun F z =>
    ∫ z', inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
  let repM : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  let S : Set (ℝ × GKEK.Phase d) := {z | z.1 ≤ 0}
  have hS : MeasurableSet S := measurableSet_le continuous_fst.measurable measurable_const
  let dXGbase : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  let dXk₁base : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  have hkernel :
      IntegrableOn |G| Ishort volume ∧
      IntegrableOn (fun z => ‖k₁ z‖) Ishort volume ∧
      IntegrableOn (fun z => ‖dXGbase z‖) Ilong volume ∧
      IntegrableOn (fun z => ‖dXk₁base z‖) Ilong volume ∧
      (∫ z in Ishort, |G z| ∂volume ≤ 2 * ε) ∧
      (∫ z in Ishort, ‖k₁ z‖ ∂volume ≤ Cker * Real.sqrt ε) ∧
      (∫ z in Ilong, ‖dXGbase z‖ ∂volume ≤ Cker * Real.rpow ε (-(1 / 2 : ℝ))) ∧
      (∫ z in Ilong, ‖dXk₁base z‖ ∂volume ≤ Cker * ε⁻¹) := by
    simpa [G, k₁, dXGbase, dXk₁base, Ishort, Ilong] using
      hkernelBounds τ₀ ε hτ₀ hε hε1
  rcases hkernel with ⟨hGon, hk₁on, hdXGbaseOn, hdXk₁baseOn,
    hGbound, hk₁bound, hdXGbaseBound, hdXk₁baseBound⟩
  have hIshort : MeasurableSet Ishort := by dsimp [Ishort]; measurability
  have hIlong : MeasurableSet Ilong := by dsimp [Ilong]; measurability
  have hχmeas : Measurable χ := hχsmooth.continuous.measurable
  have hlongRaw := retardedKernels_long_positionFDeriv_integrable
    (d := d) τ₀ ε hε χ hχmeas hχone hχrange
  have hlong : (Measurable dXG ∧ Integrable dXG volume) ∧
      (Measurable dXk₁ ∧ Integrable dXk₁ volume) := by
    simpa [G, k₁, Gτ, k₁τ, Glong, k₁long, dXG, dXk₁] using hlongRaw
  rcases hlong with ⟨⟨_, hdXGint⟩, ⟨_, hdXk₁int⟩⟩
  have hdXGon : IntegrableOn (fun z => ‖dXG z‖) Ilong volume :=
    hdXGint.norm.integrableOn
  have hdXk₁on : IntegrableOn (fun z => ‖dXk₁ z‖) Ilong volume :=
    hdXk₁int.norm.integrableOn
  have hGshortZero : ∀ z, z ∉ Ishort → |Gshort z| = 0 := by
    intro z hz
    by_cases htime : 0 < z.1 ∧ z.1 ≤ τ₀
    · have hgt : 2 * ε < z.1 := by
        by_contra hnot
        have hle : z.1 ≤ 2 * ε := le_of_not_gt hnot
        exact hz ⟨htime.1, le_min hle htime.2⟩
      have hratio : 2 ≤ z.1 / ε := (le_div_iff₀ hε).2 (by nlinarith)
      simp [Gshort, Gτ, htime, hχzero (z.1 / ε) hratio]
    · simp [Gshort, Gτ, htime]
  have hGshortDom : ∀ z ∈ Ishort, |Gshort z| ≤ |G z| := by
    intro z hz
    have htime : 0 < z.1 ∧ z.1 ≤ τ₀ :=
      ⟨hz.1, (le_trans hz.2 (min_le_right _ _))⟩
    simp only [Gshort, Gτ, ite_eq_left htime, abs_mul, abs_of_nonneg (hχrange _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχrange _).2
  have hGshortIntegral : ∫ z, |Gshort z| ∂volume ≤ 2 * ε := by
    calc
      ∫ z, |Gshort z| ∂volume ≤ ∫ z in Ishort, |G z| ∂volume :=
        integralLeSetIntegralSupportedTransl volume Ishort hIshort _ _
          (fun z => abs_nonneg (Gshort z)) (fun z => abs_nonneg (G z))
          hGshortZero hGshortDom hGon
      _ ≤ 2 * ε := hGbound
  have hk₁shortZero : ∀ z, z ∉ Ishort → ‖k₁short z‖ = 0 := by
    intro z hz
    by_cases htime : 0 < z.1 ∧ z.1 ≤ τ₀
    · have hgt : 2 * ε < z.1 := by
        by_contra hnot
        have hle : z.1 ≤ 2 * ε := le_of_not_gt hnot
        exact hz ⟨htime.1, le_min hle htime.2⟩
      have hratio : 2 ≤ z.1 / ε := (le_div_iff₀ hε).2 (by nlinarith)
      simp [k₁short, k₁τ, htime, hχzero (z.1 / ε) hratio]
    · simp [k₁short, k₁τ, htime]
  have hk₁shortDom : ∀ z ∈ Ishort, ‖k₁short z‖ ≤ ‖k₁ z‖ := by
    intro z hz
    have htime : 0 < z.1 ∧ z.1 ≤ τ₀ :=
      ⟨hz.1, (le_trans hz.2 (min_le_right _ _))⟩
    simp only [k₁short, k₁τ, ite_eq_left htime, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hχrange _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχrange _).2
  have hk₁shortIntegral : ∫ z, ‖k₁short z‖ ∂volume ≤ Cker * Real.sqrt ε := by
    calc
      ∫ z, ‖k₁short z‖ ∂volume ≤ ∫ z in Ishort, ‖k₁ z‖ ∂volume :=
        integralLeSetIntegralSupportedTransl volume Ishort hIshort _ _
          (fun z => norm_nonneg _) (fun z => norm_nonneg _)
          hk₁shortZero hk₁shortDom hk₁on
      _ ≤ Cker * Real.sqrt ε := hk₁bound
  have hdXGzero : ∀ z, z ∉ Ilong → dXG z = 0 := by
    intro z hz
    by_cases htτ : z.1 ≤ τ₀
    · have hte : z.1 < ε := by
        by_contra hnot
        exact hz ⟨le_of_not_gt hnot, htτ⟩
      have hratio : z.1 / ε ≤ 1 := (div_le_one hε).2 hte.le
      have hfun : (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) =
          fun _ => 0 := by
        funext x
        by_cases hpos : 0 < z.1
        · simp [Glong, Gτ, hpos, htτ, hχone (z.1 / ε) hratio]
        · simp [Glong, Gτ, hpos]
      dsimp [dXG]
      rw [hfun]
      simp
    · have hfun : (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) =
          fun _ => 0 := by
        funext x
        simp [Glong, Gτ, htτ]
      dsimp [dXG]
      rw [hfun]
      simp
  have hdXk₁zero : ∀ z, z ∉ Ilong → dXk₁ z = 0 := by
    intro z hz
    by_cases htτ : z.1 ≤ τ₀
    · have hte : z.1 < ε := by
        by_contra hnot
        exact hz ⟨le_of_not_gt hnot, htτ⟩
      have hratio : z.1 / ε ≤ 1 := (div_le_one hε).2 hte.le
      have hfun : (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) =
          fun _ => 0 := by
        funext x
        by_cases hpos : 0 < z.1
        · simp [k₁long, k₁τ, hpos, htτ, hχone (z.1 / ε) hratio]
        · simp [k₁long, k₁τ, hpos]
      dsimp [dXk₁]
      rw [hfun]
      simp
    · have hfun : (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) =
          fun _ => 0 := by
        funext x
        simp [k₁long, k₁τ, htτ]
      dsimp [dXk₁]
      rw [hfun]
      simp
  have hdXGdom : ∀ z ∈ Ilong, ‖dXG z‖ ≤ ‖dXGbase z‖ := by
    intro z hz
    have htime : 0 < z.1 ∧ z.1 ≤ τ₀ :=
      ⟨lt_of_lt_of_le hε hz.1, hz.2⟩
    have hcoef : 0 ≤ 1 - χ (z.1 / ε) ∧ 1 - χ (z.1 / ε) ≤ 1 := by
      constructor <;> linarith [(hχrange (z.1 / ε)).1, (hχrange (z.1 / ε)).2]
    have hfun : (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) =
        fun x => (1 - χ (z.1 / ε)) * G (z.1, GKEK.Phase.mk x z.2.p) := by
      funext x
      simp [Glong, Gτ, htime]
    have hderiv :
        fderiv ℝ (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) z.2.q =
          (1 - χ (z.1 / ε)) •
            fderiv ℝ (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p)) z.2.q := by
      rw [hfun]
      have h := congrFun (fderiv_const_smul_field (𝕜 := ℝ)
        (f := fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p))
        (c := 1 - χ (z.1 / ε))) z.2.q
      change fderiv ℝ ((1 - χ (z.1 / ε)) •
        (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p))) z.2.q = _
      exact h
    dsimp [dXG, dXGbase]
    rw [hderiv]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hcoef.2
  have hdXk₁dom : ∀ z ∈ Ilong, ‖dXk₁ z‖ ≤ ‖dXk₁base z‖ := by
    intro z hz
    have htime : 0 < z.1 ∧ z.1 ≤ τ₀ :=
      ⟨lt_of_lt_of_le hε hz.1, hz.2⟩
    have hcoef : 0 ≤ 1 - χ (z.1 / ε) ∧ 1 - χ (z.1 / ε) ≤ 1 := by
      constructor <;> linarith [(hχrange (z.1 / ε)).1, (hχrange (z.1 / ε)).2]
    have hfun : (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) =
        fun x => (1 - χ (z.1 / ε)) • k₁ (z.1, GKEK.Phase.mk x z.2.p) := by
      funext x
      simp [k₁long, k₁τ, htime]
    have hderiv :
        fderiv ℝ (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) z.2.q =
          (1 - χ (z.1 / ε)) •
            fderiv ℝ (fun x : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk x z.2.p)) z.2.q := by
      rw [hfun]
      have h := congrFun (fderiv_const_smul_field (𝕜 := ℝ)
        (f := fun x : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk x z.2.p))
        (c := 1 - χ (z.1 / ε))) z.2.q
      change fderiv ℝ ((1 - χ (z.1 / ε)) •
        (fun x : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk x z.2.p))) z.2.q = _
      exact h
    dsimp [dXk₁, dXk₁base]
    rw [hderiv]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hcoef.2
  have hdXGBaseIntegral : ∫ z, ‖dXG z‖ ∂volume ≤
      ∫ z in Ilong, ‖dXGbase z‖ ∂volume := by
    apply integralLeSetIntegralSupportedTransl volume Ilong hIlong _ _
      (fun z => norm_nonneg _) (fun z => norm_nonneg _)
      (fun z hz => by simp [hdXGzero z hz]) hdXGdom hdXGbaseOn
  have hdXk₁BaseIntegral : ∫ z, ‖dXk₁ z‖ ∂volume ≤
      ∫ z in Ilong, ‖dXk₁base z‖ ∂volume := by
    apply integralLeSetIntegralSupportedTransl volume Ilong hIlong _ _
      (fun z => norm_nonneg _) (fun z => norm_nonneg _)
      (fun z hz => by simp [hdXk₁zero z hz]) hdXk₁dom hdXk₁baseOn
  have hdXGEstimate : ∫ z, ‖dXG z‖ ∂volume ≤
      Cker * Real.rpow ε (-(1 / 2 : ℝ)) := hdXGBaseIntegral.trans hdXGbaseBound
  have hdXk₁Estimate : ∫ z, ‖dXk₁ z‖ ∂volume ≤ Cker * ε⁻¹ :=
    hdXk₁BaseIntegral.trans hdXk₁baseBound
  have htruncatedRaw :=
    GKEK.Internal.Regularity.truncatedRetardedKernels_measurable_integrable (d := d) τ₀
  have htruncated : (Measurable Gτ ∧ Integrable Gτ volume) ∧
      (Measurable k₁τ ∧ Integrable k₁τ volume) := by
    simpa [G, k₁, Gτ, k₁τ] using htruncatedRaw
  rcases htruncated with ⟨⟨hGτmeas, hGτint⟩, ⟨hk₁τmeas, hk₁τint⟩⟩
  have hconvG : Integrable (convG F₂) := by
    simpa [convG] using scalarConvolutionIntegrableTransl Gτ F₂ hGτmeas hGτint hF₂
  have hconvK₁ : Integrable (convK₁ F₁) := by
    simpa [convK₁] using vectorConvolutionIntegrableTransl k₁τ F₁
      hk₁τmeas hk₁τint hF₁
  have hconvM : Integrable convM := by
    simpa [convM] using measureConvolutionIntegrableTransl Gτ m hGτmeas hGτint
  let dG : ℝ × GKEK.Phase d → ℝ := fun z => convG F₂ (shift z) - convG F₂ z
  let dK₁ : ℝ × GKEK.Phase d → ℝ := fun z => convK₁ F₁ (shift z) - convK₁ F₁ z
  let dM : ℝ × GKEK.Phase d → ℝ := fun z => convM (shift z) - convM z
  have hshiftMP := positionTranslateMeasurePreservingTransl a
  have hdG : Integrable dG := by
    change Integrable ((convG F₂ ∘ shift) - convG F₂)
    exact (hshiftMP.integrable_comp_of_integrable hconvG).sub hconvG
  have hdK₁ : Integrable dK₁ := by
    change Integrable ((convK₁ F₁ ∘ shift) - convK₁ F₁)
    exact (hshiftMP.integrable_comp_of_integrable hconvK₁).sub hconvK₁
  have hdM : Integrable dM := by
    change Integrable ((convM ∘ shift) - convM)
    exact (hshiftMP.integrable_comp_of_integrable hconvM).sub hconvM
  have hrep := representationLemmaWithHorizon f F₁ F₂ m hf hF₁ hF₂
    hcf hcF₁ hcF₂ hcm heq
  rcases hrep with ⟨_, hformula, hhorizon⟩
  have hformulaEq : ∀ᵐ z ∂volume,
      f z = repK₁ F₁ z + repG F₂ z - repM z := by
    filter_upwards [hformula] with z hz
    rcases hz with ⟨hI₁, hI₂, hIm, hEq⟩
    simpa [G, k₁, repK₁, repG, repM] using hEq
  have hF₁lower : ∀ z ∈ Function.support F₁, -τ₀ ≤ z.1 := by
    intro z hz
    exact le_of_lt (hF₁support z hz).1
  have hF₂lower : ∀ z ∈ Function.support F₂, -τ₀ ≤ z.1 := by
    intro z hz
    exact le_of_lt (hF₂support z hz).1
  have hmlower : ∀ z ∈ m.support, -τ₀ ≤ z.1 := by
    intro z hz
    exact le_of_lt (hmsupport z hz).1
  have hτ₀nonneg : 0 ≤ τ₀ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hτ₀
  have hhorRaw := hhorizon τ₀ hτ₀nonneg hF₁lower hF₂lower hmlower
  let RepHorizon : (ℝ × GKEK.Phase d) → Prop := fun z =>
    z.1 ≤ 0 ∧
      ∃ hI₁ : Integrable
          (fun z' => inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
            (F₁ z')) volume,
        ∃ hI₂ : Integrable
          (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume,
        ∃ hIm : Integrable
          (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m,
          repK₁ F₁ z = ∫ z',
              (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
                inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
                  (F₁ z') else 0) ∂volume ∧
            repG F₂ z = ∫ z',
              (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
                G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0) ∂volume ∧
            repM z = ∫ z',
              (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
                G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) else 0) ∂m
  have hhor : ∀ᵐ z ∂volume.restrict S, RepHorizon z := by
    simpa [RepHorizon, G, k₁, repK₁, repG, repM] using hhorRaw
  have hhorImp : ∀ᵐ z ∂volume, z ∈ S → RepHorizon z :=
    (ae_restrict_iff' hS).1 hhor
  have hhorComp := hshiftMP.quasiMeasurePreserving.ae hhorImp
  have hhorCompImp : ∀ᵐ z ∂volume, z ∈ S → RepHorizon (shift z) := by
    filter_upwards [hhorComp] with z hgood hz
    exact hgood (by simpa [S, shift, positionTranslateTransl] using hz)
  have hhorShift : ∀ᵐ z ∂volume.restrict S, RepHorizon (shift z) :=
    (ae_restrict_iff' hS).2 hhorCompImp
  have hformulaShift : ∀ᵐ z ∂volume,
      f (shift z) = repK₁ F₁ (shift z) + repG F₂ (shift z) - repM (shift z) :=
    hshiftMP.quasiMeasurePreserving.ae hformulaEq
  have hformulaOn : ∀ᵐ z ∂volume.restrict S,
      f z = repK₁ F₁ z + repG F₂ z - repM z :=
    (ae_restrict_iff' hS).2 (by
      filter_upwards [hformulaEq] with z hz
      intro _
      exact hz)
  have hformulaShiftOn : ∀ᵐ z ∂volume.restrict S,
      f (shift z) = repK₁ F₁ (shift z) + repG F₂ (shift z) - repM (shift z) :=
    (ae_restrict_iff' hS).2 (by
      filter_upwards [hformulaShift] with z hz
      intro _
      exact hz)
  have hlag (z' z : ℝ × GKEK.Phase d) :
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 = z.1 - z'.1 := by
    simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    ring
  have hwindow (z' z : ℝ × GKEK.Phase d) :
      (0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀) ↔
        (0 < (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ∧
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ τ₀) := by
    rw [hlag]
  have hKintegrand (z' z : ℝ × GKEK.Phase d) :
      (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') else 0) =
        inner ℝ (k₁τ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') := by
    by_cases h : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀
    · have h' := (hwindow z' z).mp h
      rw [ite_eq_left h]
      dsimp [k₁τ]
      rw [ite_eq_left h']
    · have h' : ¬(0 < (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ∧
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ τ₀) := by
        intro h'
        exact h ((hwindow z' z).mpr h')
      rw [ite_eq_right h]
      dsimp [k₁τ]
      rw [ite_eq_right h']
      simp
  have hGintegrand (z' z : ℝ × GKEK.Phase d) :
      (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0) =
        Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' := by
    by_cases h : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀
    · have h' := (hwindow z' z).mp h
      rw [ite_eq_left h]
      dsimp [Gτ]
      rw [ite_eq_left h']
    · have h' : ¬(0 < (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ∧
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ τ₀) := by
        intro h'
        exact h ((hwindow z' z).mpr h')
      rw [ite_eq_right h]
      dsimp [Gτ]
      rw [ite_eq_right h']
      simp
  have hMintegrand (z' z : ℝ × GKEK.Phase d) :
      (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) else 0) =
        Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) := by
    by_cases h : 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀
    · have h' := (hwindow z' z).mp h
      rw [ite_eq_left h]
      dsimp [Gτ]
      rw [ite_eq_left h']
    · have h' : ¬(0 < (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ∧
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ τ₀) := by
        intro h'
        exact h ((hwindow z' z).mpr h')
      rw [ite_eq_right h]
      dsimp [Gτ]
      rw [ite_eq_right h']
  have hpoint : ∀ᵐ z ∂volume.restrict S,
      |f (shift z) - f z| ≤ |dK₁ z| + |dG z| + |dM z| := by
    filter_upwards [hformulaOn, hformulaShiftOn, hhor, hhorShift]
      with z hzf hzfs hzh hzhshift
    rcases hzh with ⟨_, ⟨hI₁, hI₂, hIm, hK, hG, hM⟩⟩
    rcases hzhshift with ⟨_, ⟨hI₁s, hI₂s, hIms, hKs, hGs, hMs⟩⟩
    have hKz : repK₁ F₁ z = convK₁ F₁ z := by
      calc
        repK₁ F₁ z = ∫ z',
            if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
              inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')
            else 0 ∂volume := hK
        _ = convK₁ F₁ z := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z' => hKintegrand z' z)
    have hGz : repG F₂ z = convG F₂ z := by
      calc
        repG F₂ z = ∫ z',
            if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
              G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z'
            else 0 ∂volume := hG
        _ = convG F₂ z := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z' => hGintegrand z' z)
    have hMz : repM z = convM z := by
      calc
        repM z = ∫ z',
            if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
              G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)
            else 0 ∂m := hM
        _ = convM z := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z' => hMintegrand z' z)
    have hKs' : repK₁ F₁ (shift z) = convK₁ F₁ (shift z) := by
      calc
        repK₁ F₁ (shift z) = ∫ z',
            if 0 < (shift z).1 - z'.1 ∧ (shift z).1 - z'.1 ≤ τ₀ then
              inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') (shift z))) (F₁ z')
            else 0 ∂volume := hKs
        _ = convK₁ F₁ (shift z) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z' => hKintegrand z' (shift z))
    have hGs' : repG F₂ (shift z) = convG F₂ (shift z) := by
      calc
        repG F₂ (shift z) = ∫ z',
            if 0 < (shift z).1 - z'.1 ∧ (shift z).1 - z'.1 ≤ τ₀ then
              G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') (shift z)) * F₂ z'
            else 0 ∂volume := hGs
        _ = convG F₂ (shift z) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z' => hGintegrand z' (shift z))
    have hMs' : repM (shift z) = convM (shift z) := by
      calc
        repM (shift z) = ∫ z',
            if 0 < (shift z).1 - z'.1 ∧ (shift z).1 - z'.1 ≤ τ₀ then
              G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') (shift z))
            else 0 ∂m := hMs
        _ = convM (shift z) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z' => hMintegrand z' (shift z))
    rw [hzf, hzfs, hKz, hGz, hMz, hKs', hGs', hMs']
    dsimp [dK₁, dG, dM]
    have hsum :
        (convK₁ F₁ (shift z) + convG F₂ (shift z) - convM (shift z)) -
          (convK₁ F₁ z + convG F₂ z - convM z) =
        (convK₁ F₁ (shift z) - convK₁ F₁ z) +
          (convG F₂ (shift z) - convG F₂ z) - (convM (shift z) - convM z) := by ring
    rw [hsum]
    calc
      |(convK₁ F₁ (shift z) - convK₁ F₁ z) +
          (convG F₂ (shift z) - convG F₂ z) -
          (convM (shift z) - convM z)| ≤
          |(convK₁ F₁ (shift z) - convK₁ F₁ z) +
            (convG F₂ (shift z) - convG F₂ z)| +
            |convM (shift z) - convM z| := abs_sub _ _
      _ ≤ |convK₁ F₁ (shift z) - convK₁ F₁ z| +
          |convG F₂ (shift z) - convG F₂ z| +
          |convM (shift z) - convM z| := by
        calc
          _ = ‖(convK₁ F₁ (shift z) - convK₁ F₁ z) +
                (convG F₂ (shift z) - convG F₂ z)‖ +
                |convM (shift z) - convM z| := rfl
          _ ≤ ‖convK₁ F₁ (shift z) - convK₁ F₁ z‖ +
                ‖convG F₂ (shift z) - convG F₂ z‖ +
                |convM (shift z) - convM z| := by
              gcongr
              exact norm_add_le _ _
          _ = _ := by simp [Real.norm_eq_abs]
  have hshift := GKEK.Internal.Regularity.translationShiftBound τ₀ ε hτ₀ hε hε1
    a ha χ hχsmooth hχone hχzero hχrange F₂ F₁ m hF₂ hF₁
  rcases hshift with ⟨hGshift, hMshift, hk₁shift⟩
  have hGcoeff : 2 * (∫ z, |Gshort z| ∂volume) +
      ‖a‖ * (∫ z, ‖dXG z‖ ∂volume) ≤ (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) := by
    have hpow : Real.rpow ‖a‖ (2 / 3 : ℝ) ≤ Real.rpow ‖a‖ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (by norm_num)
    have hpowG : ‖a‖ * Real.rpow ε (-(1 / 2 : ℝ)) =
        Real.rpow ‖a‖ (2 / 3 : ℝ) := by
      calc
        ‖a‖ * Real.rpow ε (-(1 / 2 : ℝ)) =
            Real.rpow ‖a‖ (1 : ℝ) *
              Real.rpow (Real.rpow ‖a‖ (2 / 3 : ℝ)) (-(1 / 2 : ℝ)) := by
                simp [ε, Real.rpow_one]
        _ = Real.rpow ‖a‖ (1 : ℝ) *
              Real.rpow ‖a‖ ((2 / 3 : ℝ) * (-(1 / 2 : ℝ))) := by
                congr 1
                exact (Real.rpow_mul (le_of_lt hxpos)
                  (2 / 3 : ℝ) (-(1 / 2 : ℝ))).symm
        _ = Real.rpow ‖a‖ (1 + ((2 / 3 : ℝ) * (-(1 / 2 : ℝ)))) :=
          (Real.rpow_add hxpos _ _).symm
        _ = Real.rpow ‖a‖ (2 / 3 : ℝ) := by congr 1; norm_num
    calc
      _ ≤ 4 * ε + ‖a‖ * (Cker * Real.rpow ε (-(1 / 2 : ℝ))) := by
        apply add_le_add
        · nlinarith [hGshortIntegral]
        · exact mul_le_mul_of_nonneg_left hdXGEstimate (norm_nonneg a)
      _ = 4 * Real.rpow ‖a‖ (2 / 3 : ℝ) +
            Cker * (‖a‖ * Real.rpow ε (-(1 / 2 : ℝ))) := by
        dsimp [ε]
        ring
      _ = 4 * Real.rpow ‖a‖ (2 / 3 : ℝ) +
            Cker * Real.rpow ‖a‖ (2 / 3 : ℝ) := by rw [hpowG]
      _ ≤ (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) := by nlinarith [hpow]
  have hk₁coeff : 2 * (∫ z, ‖k₁short z‖ ∂volume) +
      ‖a‖ * (∫ z, ‖dXk₁ z‖ ∂volume) ≤ 3 * Cker * Real.rpow ‖a‖ (1 / 3 : ℝ) := by
    have hsqrt : Real.sqrt ε = Real.rpow ‖a‖ (1 / 3 : ℝ) := by
      calc
        Real.sqrt ε = Real.rpow ε (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
        _ = Real.rpow (Real.rpow ‖a‖ (2 / 3 : ℝ)) (1 / 2 : ℝ) := by rfl
        _ = Real.rpow ‖a‖ ((2 / 3 : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul (le_of_lt hxpos) _ _).symm
        _ = Real.rpow ‖a‖ (1 / 3 : ℝ) := by congr 1; norm_num
    have hinv : ‖a‖ * ε⁻¹ = Real.rpow ‖a‖ (1 / 3 : ℝ) := by
      calc
        ‖a‖ * ε⁻¹ = Real.rpow ‖a‖ (1 : ℝ) *
            Real.rpow ‖a‖ (-(2 / 3 : ℝ)) := by
              simp [ε, Real.rpow_one, Real.rpow_neg (le_of_lt hxpos)]
        _ = Real.rpow ‖a‖ (1 + (-(2 / 3 : ℝ))) :=
          (Real.rpow_add hxpos _ _).symm
        _ = Real.rpow ‖a‖ (1 / 3 : ℝ) := by congr 1; norm_num
    calc
      _ ≤ 2 * (Cker * Real.sqrt ε) +
          ‖a‖ * (Cker * ε⁻¹) := by gcongr
      _ = 2 * (Cker * Real.sqrt ε) + Cker * (‖a‖ * ε⁻¹) := by ring
      _ = 3 * Cker * Real.rpow ‖a‖ (1 / 3 : ℝ) := by rw [hsqrt, hinv]; ring
  have hGshiftBound :
      ∫ z in S, |shifted (convG F₂) z - convG F₂ z| ∂volume ≤
        (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) * ∫ z, |F₂ z| ∂volume := by
    calc
      _ ≤ (2 * ∫ z, |Gshort z| ∂volume + ‖a‖ * ∫ z, ‖dXG z‖ ∂volume) *
          ∫ z, |F₂ z| ∂volume := hGshift
      _ ≤ _ := mul_le_mul_of_nonneg_right hGcoeff
          (integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => abs_nonneg (F₂ z)))
  have hMshiftBound :
      ∫ z in S, |shifted convM z - convM z| ∂volume ≤
        (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) * (m Set.univ).toReal := by
    calc
      _ ≤ (2 * ∫ z, |Gshort z| ∂volume + ‖a‖ * ∫ z, ‖dXG z‖ ∂volume) *
          (m Set.univ).toReal := hMshift
      _ ≤ _ := mul_le_mul_of_nonneg_right hGcoeff ENNReal.toReal_nonneg
  have hKshiftBound :
      ∫ z in S, |shifted (convK₁ F₁) z - convK₁ F₁ z| ∂volume ≤
        3 * Cker * Real.rpow ‖a‖ (1 / 3 : ℝ) * ∫ z, ‖F₁ z‖ ∂volume := by
    calc
      _ ≤ (2 * ∫ z, ‖k₁short z‖ ∂volume + ‖a‖ * ∫ z, ‖dXk₁ z‖ ∂volume) *
          ∫ z, ‖F₁ z‖ ∂volume := hk₁shift
      _ ≤ _ := mul_le_mul_of_nonneg_right hk₁coeff
          (integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => norm_nonneg (F₁ z)))
  have hnormF₁ := l1Norm_eq_eLpNormToRealTransl hF₁
  have hnormF₂ := l1Norm_eq_eLpNormToRealTransl hF₂
  have hdGOn : IntegrableOn (fun z => |dG z|) S volume := hdG.norm.integrableOn
  have hdK₁On : IntegrableOn (fun z => |dK₁ z|) S volume := by
    simpa only [Real.norm_eq_abs] using hdK₁.norm.integrableOn
  have hdMOn : IntegrableOn (fun z => |dM z|) S volume := by
    simpa only [Real.norm_eq_abs] using hdM.norm.integrableOn
  have hleftOn : IntegrableOn (fun z => |f (shift z) - f z|) S volume := by
    have hshiftf : Integrable (fun z => f (shift z)) :=
      hshiftMP.integrable_comp_of_integrable hf
    exact ((hshiftf.sub hf).norm).integrableOn
  have hpointInt : ∫ z in S, |f (shift z) - f z| ∂volume ≤
      ∫ z in S, |dK₁ z| + |dG z| + |dM z| ∂volume := by
    apply integral_mono_ae hleftOn ((hdK₁On.add hdGOn).add hdMOn)
    exact hpoint
  have hsumInt :
      ∫ z in S, |dK₁ z| + |dG z| + |dM z| ∂volume =
        (∫ z in S, |dK₁ z| ∂volume) +
          (∫ z in S, |dG z| ∂volume) +
          (∫ z in S, |dM z| ∂volume) := by
    calc
      ∫ z in S, (|dK₁ z| + |dG z|) + |dM z| ∂volume =
          (∫ z in S, |dK₁ z| + |dG z| ∂volume) +
            ∫ z in S, |dM z| ∂volume :=
        integral_add (hdK₁On.add hdGOn) hdMOn
      _ = (∫ z in S, |dK₁ z| ∂volume) +
            (∫ z in S, |dG z| ∂volume) +
            (∫ z in S, |dM z| ∂volume) := by
        rw [integral_add hdK₁On hdGOn]
  have hCkerG : 4 + Cker ≤ C := by dsimp [C]; nlinarith [hCker]
  have hCkerK : 3 * Cker ≤ C := by dsimp [C]; nlinarith [hCker]
  have hKOnBound : ∫ z in S, |dK₁ z| ∂volume ≤
      3 * Cker * Real.rpow ‖a‖ (1 / 3 : ℝ) * (eLpNorm F₁ 1 volume).toReal := by
    simpa [dK₁, shifted, shift, positionTranslateTransl, hnormF₁] using hKshiftBound
  have hGOnBound : ∫ z in S, |dG z| ∂volume ≤
      (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) * (eLpNorm F₂ 1 volume).toReal := by
    have hnormF₂abs : ∫ z, |F₂ z| ∂volume = (eLpNorm F₂ 1 volume).toReal := by
      simpa [Real.norm_eq_abs] using hnormF₂
    calc
      ∫ z in S, |dG z| ∂volume ≤
          (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) * ∫ z, |F₂ z| ∂volume := by
        simpa [dG, shifted, shift, positionTranslateTransl] using hGshiftBound
      _ = (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (eLpNorm F₂ 1 volume).toReal := by rw [hnormF₂abs]
  have hMOnBound : ∫ z in S, |dM z| ∂volume ≤
      (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) * (m Set.univ).toReal := by
    simpa [dM, shifted, shift, positionTranslateTransl] using hMshiftBound
  have hfinal :
      ∫ z in S, |f (shift z) - f z| ∂volume ≤
        C * Real.rpow ‖a‖ (1 / 3 : ℝ) *
          ((eLpNorm F₁ 1 volume).toReal + (eLpNorm F₂ 1 volume).toReal +
            (m Set.univ).toReal) := by
    calc
      _ ≤ ∫ z in S, |dK₁ z| + |dG z| + |dM z| ∂volume := hpointInt
      _ = (∫ z in S, |dK₁ z| ∂volume) +
            (∫ z in S, |dG z| ∂volume) +
            (∫ z in S, |dM z| ∂volume) := hsumInt
      _ ≤ 3 * Cker * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (eLpNorm F₁ 1 volume).toReal +
          (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (eLpNorm F₂ 1 volume).toReal +
          (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) * (m Set.univ).toReal := by
            exact add_le_add (add_le_add hKOnBound hGOnBound) hMOnBound
      _ ≤ _ := by
        have hpowNonneg : 0 ≤ Real.rpow ‖a‖ (1 / 3 : ℝ) :=
          (Real.rpow_pos_of_pos hxpos _).le
        have hN₁ : 0 ≤ (eLpNorm F₁ 1 volume).toReal := ENNReal.toReal_nonneg
        have hN₂ : 0 ≤ (eLpNorm F₂ 1 volume).toReal := ENNReal.toReal_nonneg
        have hmN : 0 ≤ (m Set.univ).toReal := ENNReal.toReal_nonneg
        have h₁ : 3 * Cker * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (eLpNorm F₁ 1 volume).toReal ≤
              C * Real.rpow ‖a‖ (1 / 3 : ℝ) * (eLpNorm F₁ 1 volume).toReal := by
          calc
            _ = (3 * Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                  (eLpNorm F₁ 1 volume).toReal := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCkerK hpowNonneg) hN₁
        have h₂ : (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (eLpNorm F₂ 1 volume).toReal ≤
              C * Real.rpow ‖a‖ (1 / 3 : ℝ) * (eLpNorm F₂ 1 volume).toReal := by
          calc
            _ = (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                  (eLpNorm F₂ 1 volume).toReal := by rfl
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCkerG hpowNonneg) hN₂
        have h₃ : (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
            (m Set.univ).toReal ≤
              C * Real.rpow ‖a‖ (1 / 3 : ℝ) * (m Set.univ).toReal := by
          calc
            _ = (4 + Cker) * Real.rpow ‖a‖ (1 / 3 : ℝ) *
                  (m Set.univ).toReal := by rfl
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCkerG hpowNonneg) hmN
        calc
          _ ≤ C * Real.rpow ‖a‖ (1 / 3 : ℝ) * (eLpNorm F₁ 1 volume).toReal +
                C * Real.rpow ‖a‖ (1 / 3 : ℝ) * (eLpNorm F₂ 1 volume).toReal +
                C * Real.rpow ‖a‖ (1 / 3 : ℝ) * (m Set.univ).toReal :=
              add_le_add (add_le_add h₁ h₂) h₃
          _ = _ := by ring
  simpa [S, shifted, shift, positionTranslateTransl] using hfinal

end GKEK.Internal.Regularity

end

