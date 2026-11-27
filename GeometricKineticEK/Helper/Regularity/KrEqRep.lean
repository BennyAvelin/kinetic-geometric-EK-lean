/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrEqFubiniInv
public import GeometricKineticEK.Helper.Regularity.KrLemRepAssociativity
public import GeometricKineticEK.Helper.Regularity.KrLemRepIntegrability
public import GeometricKineticEK.Helper.Regularity.KrLemRepMoveDivergence
public import GeometricKineticEK.Helper.Regularity.KrLemRepSmoothing

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Group.Convolution.ApproximateIdentity
import TauCeti.MeasureTheory.Group.Convolution.Pointwise

/-! # Retarded representation formula -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace GKEK.Internal.Regularity

private theorem krEqRepPhaseQContinuous {d : ℕ} :
    Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp (p := (2 : ℝ≥0∞)) x).1)
  exact continuous_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous

private theorem krEqRepPhasePContinuous {d : ℕ} :
    Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp (p := (2 : ℝ≥0∞)) x).2)
  exact continuous_snd.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous

private theorem krEqRepPhaseMkContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous fun x : GKEK.Pos d × GKEK.Pos d =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm x
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous

private theorem krEqRepMulContinuous {d : ℕ} :
    Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul x.1 x.2) := by
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (x.1.1 + x.2.1,
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)))
  have ht : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.1 + x.2.1) :=
    (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
  refine ht.prodMk ?_
  have hq : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by
    exact ((krEqRepPhaseQContinuous.comp (continuous_snd.comp continuous_fst)).add
      (krEqRepPhaseQContinuous.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_fst.comp continuous_snd).smul
        (krEqRepPhasePContinuous.comp (continuous_snd.comp continuous_fst)))
  have hp : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.p + x.2.2.p) :=
    (krEqRepPhasePContinuous.comp (continuous_snd.comp continuous_fst)).add
      (krEqRepPhasePContinuous.comp (continuous_snd.comp continuous_snd))
  exact krEqRepPhaseMkContinuous.comp (hq.prodMk hp)

private theorem krEqRepInvContinuous {d : ℕ} :
    Continuous (GKEK.kolmogorovInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  change Continuous (fun x : ℝ × GKEK.Phase d =>
    (-x.1, GKEK.Phase.mk (-x.2.q + x.1 • x.2.p) (-x.2.p)))
  have ht : Continuous (fun x : ℝ × GKEK.Phase d => -x.1) :=
    continuous_neg.comp continuous_fst
  have hq : Continuous (fun x : ℝ × GKEK.Phase d => -x.2.q + x.1 • x.2.p) :=
    (krEqRepPhaseQContinuous.comp continuous_snd).neg.add
      (continuous_fst.smul (krEqRepPhasePContinuous.comp continuous_snd))
  have hp : Continuous (fun x : ℝ × GKEK.Phase d => -x.2.p) :=
    (krEqRepPhasePContinuous.comp continuous_snd).neg
  exact ht.prodMk (krEqRepPhaseMkContinuous.comp (hq.prodMk hp))

private instance instKrEqRepKolmogorovGroup (d : ℕ) : Group (ℝ × GKEK.Phase d) where
  one := (0, GKEK.Phase.mk 0 0)
  mul := GKEK.kolmogorovMul
  inv := GKEK.kolmogorovInv
  mul_assoc := by
    intro a b c
    change GKEK.kolmogorovMul (GKEK.kolmogorovMul a b) c =
      GKEK.kolmogorovMul a (GKEK.kolmogorovMul b c)
    ext
    · simp [GKEK.kolmogorovMul, add_assoc]
    · apply WithLp.ofLp_injective 2
      simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      constructor <;> module
  one_mul := by
    intro a
    change GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0) a = a
    simp only [GKEK.kolmogorovMul]
    ext
    · simp
    · apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rfl
  mul_one := by
    intro a
    change GKEK.kolmogorovMul a (0, GKEK.Phase.mk 0 0) = a
    simp only [GKEK.kolmogorovMul]
    ext
    · simp
    · apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rfl
  inv_mul_cancel := by
    intro a
    change GKEK.kolmogorovMul (GKEK.kolmogorovInv a) a =
      (0, GKEK.Phase.mk 0 0)
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    ext
    · simp
    · apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private instance instKrEqRepKolmogorovTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (ℝ × GKEK.Phase d) where
  continuous_mul := by
    change Continuous (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul p.1 p.2)
    exact krEqRepMulContinuous
  continuous_inv := krEqRepInvContinuous

private theorem krEqRepGroupMul {d : ℕ} (a b : ℝ × GKEK.Phase d) :
    a * b = GKEK.kolmogorovMul a b := rfl

private theorem krEqRepGroupInv {d : ℕ} (a : ℝ × GKEK.Phase d) :
    a⁻¹ = GKEK.kolmogorovInv a := rfl

private instance instKrEqRepVolumeLeftInvariant (d : ℕ) :
    Measure.IsMulLeftInvariant (volume : Measure (ℝ × GKEK.Phase d)) := by
  refine ⟨fun a => ?_⟩
  change Measure.map (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) volume = volume
  apply Measure.ext_of_lintegral
  intro k hk
  have hmeas : Measurable (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) := by
    exact krEqRepMulContinuous.comp (continuous_const.prodMk continuous_id) |>.measurable
  rw [MeasureTheory.lintegral_map hk hmeas]
  have h := (GKEK.Internal.Regularity.fubiniInv k hk).1 (GKEK.kolmogorovInv a)
  have hinv : GKEK.kolmogorovInv (GKEK.kolmogorovInv a) = a := inv_inv a
  simpa [hinv] using h

private instance instKrEqRepVolumeHaar (d : ℕ) :
    Measure.IsHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  exact {}

private theorem krEqRepMollifierExists {d : ℕ} (n : ℕ) :
    ∃ ρ : ℝ × GKEK.Phase d → ℝ,
      HasCompactSupport ρ ∧ ContDiff ℝ ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧
        (∫ z, ρ z ∂(volume : Measure (ℝ × GKEK.Phase d))) = 1 ∧
        tsupport ρ ⊆ Metric.ball (0, GKEK.Phase.mk 0 0) (1 / (n + 1 : ℝ)) := by
  let e : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let r : ℝ := 1 / (n + 1 : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨f, hfs, hfc, hfd, hfrange, hfe⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds e hr)
  let mass : ℝ := ∫ z, f z ∂(volume : Measure (ℝ × GKEK.Phase d))
  have hfcont : Continuous f := hfd.continuous
  have hfi : Integrable f (volume : Measure (ℝ × GKEK.Phase d)) :=
    hfcont.integrable_of_hasCompactSupport hfc
  have hfnn : ∀ z, 0 ≤ f z := fun z => (hfrange (Set.mem_range_self z)).1
  have hmass : 0 < mass := by
    dsimp [mass]
    exact integral_pos_of_integrable_nonneg_ne_zero hfcont hfi hfnn (by rw [hfe]; norm_num)
  refine ⟨mass⁻¹ • f, ?_, ?_, ?_, ?_, ?_⟩
  · change IsCompact (tsupport (mass⁻¹ • f))
    exact hfc.of_isClosed_subset (isClosed_tsupport _) <|
      tsupport_smul_subset_right (fun _ : ℝ × GKEK.Phase d => mass⁻¹) f
  · exact contDiff_const.smul hfd
  · intro z
    change 0 ≤ mass⁻¹ * f z
    exact mul_nonneg (inv_nonneg.mpr hmass.le) (hfnn z)
  · dsimp [mass]
    change (∫ z, (∫ w, f w ∂volume)⁻¹ • f z ∂volume) = 1
    rw [integral_smul]
    exact inv_mul_cancel₀ hmass.ne'
  · exact (tsupport_smul_subset_right (fun _ : ℝ × GKEK.Phase d => mass⁻¹) f).trans hfs

private noncomputable def krEqRepMollifier {d : ℕ} (n : ℕ) :
    ℝ × GKEK.Phase d → ℝ := Classical.choose (krEqRepMollifierExists (d := d) n)

private theorem krEqRepMollifier_spec {d : ℕ} (n : ℕ) :
    HasCompactSupport (krEqRepMollifier (d := d) n) ∧
    ContDiff ℝ ∞ (krEqRepMollifier (d := d) n) ∧
    (∀ z, 0 ≤ krEqRepMollifier (d := d) n z) ∧
    (∫ z, krEqRepMollifier (d := d) n z ∂(volume : Measure (ℝ × GKEK.Phase d))) = 1 ∧
    tsupport (krEqRepMollifier (d := d) n) ⊆
      Metric.ball (0, GKEK.Phase.mk 0 0) (1 / (n + 1 : ℝ)) := by
  exact Classical.choose_spec (krEqRepMollifierExists (d := d) n)

private instance instKrEqRepFactOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private theorem krEqRepMollifierIntegrable {d : ℕ} (n : ℕ) :
    Integrable (krEqRepMollifier (d := d) n) (volume : Measure (ℝ × GKEK.Phase d)) := by
  exact (krEqRepMollifier_spec n).2.1.continuous.integrable_of_hasCompactSupport
    (krEqRepMollifier_spec n).1

private noncomputable def krEqRepKernelL1 {d : ℕ} (n : ℕ) :
    Lp ℝ 1 (volume : Measure (ℝ × GKEK.Phase d)) :=
  (krEqRepMollifierIntegrable (d := d) n).toL1 (krEqRepMollifier n)

private theorem krEqRepKernelNonneg {d : ℕ} (n : ℕ) :
    0 ≤ krEqRepKernelL1 (d := d) n := by
  apply (Lp.coeFn_nonneg (krEqRepKernelL1 (d := d) n)).1
  filter_upwards [(krEqRepMollifierIntegrable (d := d) n).coeFn_toL1] with y hy
  change 0 ≤ (krEqRepMollifierIntegrable (d := d) n).toL1
    (krEqRepMollifier (d := d) n) y
  rw [hy]
  exact (krEqRepMollifier_spec n).2.2.1 y

private theorem krEqRepKernelIntegral {d : ℕ} (n : ℕ) :
    ∫ y, krEqRepKernelL1 (d := d) n y ∂(volume : Measure (ℝ × GKEK.Phase d)) = 1 := by
  change ∫ y, (krEqRepMollifierIntegrable (d := d) n).toL1
      (krEqRepMollifier (d := d) n) y ∂volume = 1
  calc
    _ = ∫ y, krEqRepMollifier (d := d) n y ∂volume :=
      integral_congr_ae (krEqRepMollifierIntegrable (d := d) n).coeFn_toL1
    _ = 1 := (krEqRepMollifier_spec n).2.2.2.1

private theorem krEqRepKernelConcentrates {d : ℕ} {U : Set (ℝ × GKEK.Phase d)}
    (hU : U ∈ 𝓝 (1 : ℝ × GKEK.Phase d)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ᵐ y ∂(volume : Measure (ℝ × GKEK.Phase d)),
        y ∉ U → krEqRepKernelL1 (d := d) n y = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hr : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hr.eventually (Iio_mem_nhds hε)] with n hn
  filter_upwards [(krEqRepMollifierIntegrable (d := d) n).coeFn_toL1] with y hy
  intro hyU
  change (krEqRepMollifierIntegrable (d := d) n).toL1
      (krEqRepMollifier (d := d) n) y = 0
  rw [hy]
  by_contra hρ
  have hys : y ∈ Function.support (krEqRepMollifier (d := d) n) := by
    simpa [Function.mem_support] using hρ
  have hyt : y ∈ tsupport (krEqRepMollifier (d := d) n) := subset_tsupport _ hys
  have hym := (krEqRepMollifier_spec n).2.2.2.2 hyt
  have hdist : dist y (1 : ℝ × GKEK.Phase d) < ε := by
    exact lt_of_lt_of_le (Metric.mem_ball.mp hym) (le_of_lt hn)
  exact hyU (hball (Metric.mem_ball.mpr hdist))

private noncomputable def krEqRepMollification {d : ℕ}
    (u : ℝ × GKEK.Phase d → ℝ) (n : ℕ) : ℝ × GKEK.Phase d → ℝ :=
  fun z => ∫ y,
    krEqRepMollifier (d := d) n y *
      u (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume

private noncomputable def krEqRepG {d : ℕ} : ℝ × GKEK.Phase d → ℝ :=
  fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2

private noncomputable def krEqRepK₁ {d : ℕ} : ℝ × GKEK.Phase d → GKEK.Pos d :=
  fun z => z.1 • GKEK.gradQ
      (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z +
    GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z

private noncomputable def krEqRepScalarConvolution {d : ℕ}
    (h : ℝ × GKEK.Phase d → ℝ) : ℝ × GKEK.Phase d → ℝ := fun z =>
  ∫ z', krEqRepG (d := d) (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume

private noncomputable def krEqRepVectorConvolution {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) : ℝ × GKEK.Phase d → ℝ := fun z =>
  ∫ z', inner ℝ
    ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
      GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
      GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume

private noncomputable def krEqRepMeasureConvolution {d : ℕ}
    (m : Measure (ℝ × GKEK.Phase d)) : ℝ × GKEK.Phase d → ℝ := fun z =>
  ∫ z', krEqRepG (d := d)
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m

private theorem krEqRepPhaseMkQp {d : ℕ} (z : GKEK.Phase d) :
    GKEK.Phase.mk z.q z.p = z := by
  change WithLp.toLp 2 (WithLp.ofLp z) = z
  exact WithLp.toLp_ofLp 2 z

private theorem krEqRepDataLowerBound {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) (hcm : IsCompact m.support) :
    ∃ b : ℝ,
      (∀ z ∈ Function.support f, b ≤ z.1) ∧
      (∀ z ∈ Function.support F₁, b ≤ z.1) ∧
      (∀ z ∈ Function.support F₂, b ≤ z.1) ∧
      (∀ z ∈ m.support, b ≤ z.1) := by
  let S : Set (ℝ × GKEK.Phase d) :=
    ((tsupport f ∪ tsupport F₁) ∪ tsupport F₂) ∪ m.support
  have hS : IsCompact S := by
    exact ((hcf.union hcF₁).union hcF₂).union hcm
  obtain ⟨b, hb⟩ := hS.bddBelow_image continuous_fst.continuousOn
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inl (Or.inl (Or.inl (subset_tsupport _ hz))), rfl⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inl (Or.inl (Or.inr (subset_tsupport _ hz))), rfl⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inl (Or.inr (subset_tsupport _ hz)), rfl⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inr hz, rfl⟩

private theorem krEqRepConvolutionsLocallyIntegrable {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m] (hcm : IsCompact m.support) :
    LocallyIntegrableOn (krEqRepScalarConvolution F₂) Set.univ volume ∧
    LocallyIntegrableOn (krEqRepVectorConvolution F₁) Set.univ volume ∧
    LocallyIntegrableOn (krEqRepMeasureConvolution m) Set.univ volume := by
  obtain ⟨b, hbf, hbF₁, hbF₂, hbm⟩ :=
    krEqRepDataLowerBound f F₁ F₂ m hcf hcF₁ hcF₂ hcm
  have hlocalScalar : LocallyIntegrableOn (krEqRepScalarConvolution F₂) Set.univ volume := by
    intro z hz
    let T : ℝ := z.1 + 1
    let A : Set (ℝ × GKEK.Phase d) := {w | w.1 ≤ T}
    have hA : MeasurableSet A := measurableSet_le continuous_fst.measurable measurable_const
    have hAT : A ⊆ {w | w.1 ≤ T} := fun _ hw => hw
    have hresult := retardedConvolutionIntegrability b T F₂ F₁ m hF₂ hF₁ hbF₂ hbF₁ hbm A hA hAT
    have hV : IsOpen {w : ℝ × GKEK.Phase d | w.1 < T} :=
      isOpen_lt continuous_fst continuous_const
    have hzV : z ∈ {w : ℝ × GKEK.Phase d | w.1 < T} := by
      dsimp [T]
      linarith
    have hAhd : A ∈ 𝓝 z := Filter.mem_of_superset (hV.mem_nhds hzV) (by
      intro w hw
      change w.1 < T at hw
      exact le_of_lt hw)
    have hzA : z ∈ A := mem_of_mem_nhds hAhd
    have hzInt := hresult.1 z hzA
    rw [nhdsWithin_eq_nhds.2 hAhd] at hzInt
    change IntegrableAtFilter (fun z => ∫ z',
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 * F₂ z' ∂volume)
      (𝓝[Set.univ] z) volume
    simpa only [nhdsWithin_univ] using hzInt
  have hlocalVector : LocallyIntegrableOn (krEqRepVectorConvolution F₁) Set.univ volume := by
    intro z hz
    let T : ℝ := z.1 + 1
    let A : Set (ℝ × GKEK.Phase d) := {w | w.1 ≤ T}
    have hA : MeasurableSet A := measurableSet_le continuous_fst.measurable measurable_const
    have hAT : A ⊆ {w | w.1 ≤ T} := fun _ hw => hw
    have hresult := retardedConvolutionIntegrability b T F₂ F₁ m hF₂ hF₁ hbF₂ hbF₁ hbm A hA hAT
    have hV : IsOpen {w : ℝ × GKEK.Phase d | w.1 < T} :=
      isOpen_lt continuous_fst continuous_const
    have hzV : z ∈ {w : ℝ × GKEK.Phase d | w.1 < T} := by
      dsimp [T]
      linarith
    have hAhd : A ∈ 𝓝 z := Filter.mem_of_superset (hV.mem_nhds hzV) (by
      intro w hw
      change w.1 < T at hw
      exact le_of_lt hw)
    have hzA : z ∈ A := mem_of_mem_nhds hAhd
    have hzInt := hresult.2.1 z hzA
    rw [nhdsWithin_eq_nhds.2 hAhd] at hzInt
    change IntegrableAtFilter (fun z => ∫ z', inner ℝ
      ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
        GKEK.gradQ (fun w => retardedKernel w.1 w.2)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
        GKEK.gradP (fun w => retardedKernel w.1 w.2)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') ∂volume)
      (𝓝[Set.univ] z) volume
    simpa only [nhdsWithin_univ] using hzInt
  have hlocalMeasure : LocallyIntegrableOn (krEqRepMeasureConvolution m) Set.univ volume := by
    intro z hz
    let T : ℝ := z.1 + 1
    let A : Set (ℝ × GKEK.Phase d) := {w | w.1 ≤ T}
    have hA : MeasurableSet A := measurableSet_le continuous_fst.measurable measurable_const
    have hAT : A ⊆ {w | w.1 ≤ T} := fun _ hw => hw
    have hresult := retardedConvolutionIntegrability b T F₂ F₁ m hF₂ hF₁ hbF₂ hbF₁ hbm A hA hAT
    have hV : IsOpen {w : ℝ × GKEK.Phase d | w.1 < T} :=
      isOpen_lt continuous_fst continuous_const
    have hzV : z ∈ {w : ℝ × GKEK.Phase d | w.1 < T} := by
      dsimp [T]
      linarith
    have hAhd : A ∈ 𝓝 z := Filter.mem_of_superset (hV.mem_nhds hzV) (by
      intro w hw
      change w.1 < T at hw
      exact le_of_lt hw)
    have hzA : z ∈ A := mem_of_mem_nhds hAhd
    have hzInt := hresult.2.2.1 z hzA
    rw [nhdsWithin_eq_nhds.2 hAhd] at hzInt
    change IntegrableAtFilter (fun z => ∫ z',
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 ∂m)
      (𝓝[Set.univ] z) volume
    simpa only [nhdsWithin_univ] using hzInt
  exact ⟨hlocalScalar, hlocalVector, hlocalMeasure⟩

set_option maxHeartbeats 400000 in
-- Localizing to a compact set and unfolding the kinetic-group convolution normal form need extra
-- reduction fuel in this estimate.
private theorem krEqRepLocalApproximation {d : ℕ}
    (u : ℝ × GKEK.Phase d → ℝ)
    (hu : LocallyIntegrableOn u Set.univ (volume : Measure (ℝ × GKEK.Phase d)))
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K) :
    (∀ n : ℕ, IntegrableOn
      (fun z => |krEqRepMollification u n z - u z|) K
      (volume : Measure (ℝ × GKEK.Phase d))) ∧
    Tendsto (fun n : ℕ =>
      ∫ z in K, |krEqRepMollification u n z - u z| ∂(volume : Measure (ℝ × GKEK.Phase d)))
      atTop (𝓝 0) := by
  classical
  let e : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let B : Set (ℝ × GKEK.Phase d) := Metric.closedBall e 1
  let trans : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d :=
    fun p => GKEK.kolmogorovMul (GKEK.kolmogorovInv p.1) p.2
  let C : Set (ℝ × GKEK.Phase d) := trans '' (B ×ˢ K)
  have htrans : Continuous trans := by
    exact krEqRepMulContinuous.comp
      ((krEqRepInvContinuous.comp continuous_fst).prodMk continuous_snd)
  have hC : IsCompact C := (isCompact_closedBall e 1).prod hK |>.image htrans
  have hCmeas : MeasurableSet C := hC.measurableSet
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKsub : K ⊆ C := by
    intro z hz
    refine ⟨(e, z), ⟨?_, hz⟩, ?_⟩
    · exact Metric.mem_closedBall.mpr (by simp [e])
    · have hInv : GKEK.kolmogorovInv e = (1 : ℝ × GKEK.Phase d) := by
        change (1 : ℝ × GKEK.Phase d)⁻¹ = 1
        exact inv_one
      change GKEK.kolmogorovMul (GKEK.kolmogorovInv e) z = z
      rw [hInv]
      change (1 : ℝ × GKEK.Phase d) * z = z
      exact one_mul z
  let H : ℝ × GKEK.Phase d → ℝ := C.indicator u
  have hUint : IntegrableOn u C (volume : Measure (ℝ × GKEK.Phase d)) :=
    hu.integrableOn_compact_subset (Set.subset_univ C) hC
  have hHint : Integrable H (volume : Measure (ℝ × GKEK.Phase d)) :=
    (integrable_indicator_iff hCmeas).2 hUint
  have hHmem : MemLp H 1 (volume : Measure (ℝ × GKEK.Phase d)) :=
    memLp_one_iff_integrable.mpr hHint
  let Hlp : Lp ℝ 1 (volume : Measure (ℝ × GKEK.Phase d)) := hHmem.toLp H
  let conv : ℕ → Lp ℝ 1 (volume : Measure (ℝ × GKEK.Phase d)) := fun n =>
    Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d)) 1
      ENNReal.one_ne_top (krEqRepKernelL1 n) Hlp
  let diff : ℕ → Lp ℝ 1 (volume : Measure (ℝ × GKEK.Phase d)) :=
    fun n => conv n - Hlp
  have hρint (n : ℕ) : Integrable (krEqRepMollifier (d := d) n)
      (volume : Measure (ℝ × GKEK.Phase d)) := krEqRepMollifierIntegrable n
  have hconv : Tendsto conv atTop (𝓝 Hlp) :=
    Lp.tendsto_convolutionL_left
      (fun n => krEqRepKernelNonneg n)
      (fun n => krEqRepKernelIntegral n)
      (fun U hU => krEqRepKernelConcentrates hU) Hlp
  have hconvNorm : Tendsto (fun n => ‖diff n‖) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => Hlp) atTop (𝓝 Hlp) := tendsto_const_nhds
    simpa [dist_eq_norm] using hconv.dist hconst
  have hrep (n : ℕ) :
      (conv n : ℝ × GKEK.Phase d → ℝ) =ᵐ[volume]
        fun z => ∫ y, krEqRepMollifier (d := d) n y *
          H (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume := by
    have h := (hρint n).convolutionL_toLp_ae_eq
      (hp := ENNReal.one_ne_top) hHmem
    simpa only [conv, Hlp, krEqRepKernelL1, krEqRepGroupInv, krEqRepGroupMul,
      smul_eq_mul] using h
  have hlocalEq (n : ℕ) (z : ℝ × GKEK.Phase d) (hz : z ∈ K) :
      (∫ y, krEqRepMollifier (d := d) n y *
        H (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) =
      krEqRepMollification u n z := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hyρ : krEqRepMollifier (d := d) n y = 0
    · simp [hyρ]
    · have hys := subset_tsupport (krEqRepMollifier (d := d) n)
        (by simpa [Function.mem_support] using hyρ)
      have hyball := (krEqRepMollifier_spec n).2.2.2.2 hys
      have hdist : dist y e ≤ 1 := by
        apply le_trans (le_of_lt (Metric.mem_ball.mp hyball))
        have hn : (1 : ℝ) / (n + 1) ≤ 1 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1))]
          norm_num
        exact hn
      have hyB : y ∈ B := Metric.mem_closedBall.mpr hdist
      have hsample : GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ C :=
        ⟨(y, z), ⟨hyB, hz⟩, rfl⟩
      change krEqRepMollifier (d := d) n y *
        (if GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ C
          then u (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) else 0) = _
      simp [hsample]
  have hHval (z : ℝ × GKEK.Phase d) (hz : z ∈ K) : H z = u z := by
    simp [H, hKsub hz]
  have hdiffCoe (n : ℕ) :
      (diff n : ℝ × GKEK.Phase d → ℝ) =ᵐ[volume]
        fun z => (conv n : ℝ × GKEK.Phase d → ℝ) z - H z := by
    have hcoe := Lp.coeFn_sub (conv n) Hlp
    have hHcoe := MemLp.coeFn_toLp hHmem
    filter_upwards [hcoe, hHcoe] with z hzsub hzH
    calc
      (diff n : ℝ × GKEK.Phase d → ℝ) z =
          (conv n : ℝ × GKEK.Phase d → ℝ) z -
            (Hlp : ℝ × GKEK.Phase d → ℝ) z := hzsub
      _ = _ := by rw [hzH]
  have hglobalInt (n : ℕ) : Integrable
      (fun z => |(diff n : ℝ × GKEK.Phase d → ℝ) z|)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    simpa only [Real.norm_eq_abs] using
      (L1.integrable_coeFn (diff n)).norm
  have hnormEq (n : ℕ) :
      ‖diff n‖ = ∫ z, |(diff n : ℝ × GKEK.Phase d → ℝ) z| ∂volume := by
    change lpNorm (diff n : ℝ × GKEK.Phase d → ℝ) 1 volume = _
    rw [lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable _)]
    simp only [Real.norm_eq_abs]
  have hlocalErrorEq (n : ℕ) :
      (fun z => |krEqRepMollification u n z - u z|) =ᵐ[volume.restrict K]
        fun z => |(diff n : ℝ × GKEK.Phase d → ℝ) z| := by
    filter_upwards [(hrep n).restrict, ae_restrict_mem hKmeas,
      (hdiffCoe n).restrict] with z hz hzK hdiff
    have hsample := hlocalEq n z hzK
    have hvalue := hHval z hzK
    calc
      |krEqRepMollification u n z - u z| =
          |(conv n : ℝ × GKEK.Phase d → ℝ) z - H z| := by
              rw [← hsample, ← hvalue, ← hz]
      _ = |(diff n : ℝ × GKEK.Phase d → ℝ) z| := congrArg abs hdiff.symm
  have hlocalIntegrable (n : ℕ) : IntegrableOn
      (fun z => |krEqRepMollification u n z - u z|) K
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    have hrestrict : volume.restrict K ≤ (volume : Measure (ℝ × GKEK.Phase d)) :=
      Measure.restrict_le_self
    have h := (hglobalInt n).mono_measure hrestrict
    exact h.congr (hlocalErrorEq n).symm
  have hlocalBound (n : ℕ) :
      ∫ z in K, |krEqRepMollification u n z - u z| ∂volume ≤
        ‖diff n‖ := by
    rw [hnormEq]
    rw [integral_congr_ae (hlocalErrorEq n)]
    exact integral_mono_measure volume.restrict_le_self
      (Filter.Eventually.of_forall fun z => abs_nonneg _)
      (hglobalInt n)
  have hlocalNonneg (n : ℕ) :
      0 ≤ ∫ z in K, |krEqRepMollification u n z - u z| ∂volume :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hlow : (fun _ : ℕ => (0 : ℝ)) ≤
      fun n => ∫ z in K, |krEqRepMollification u n z - u z| ∂volume := by
    intro n
    exact hlocalNonneg n
  have hup : (fun n => ∫ z in K, |krEqRepMollification u n z - u z| ∂volume) ≤
      fun n => ‖Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d)) 1
        ENNReal.one_ne_top (krEqRepKernelL1 n) Hlp - Hlp‖ := by
    intro n
    exact hlocalBound n
  refine ⟨hlocalIntegrable, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hconvNorm hlow hup

private theorem krEqRepSmoothedIdentity {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m] (hcm : IsCompact m.support)
    (heq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m)
    (n : ℕ) :
    ∀ z, krEqRepMollification f n z = krEqRepMollification
      (fun w => krEqRepVectorConvolution F₁ w + krEqRepScalarConvolution F₂ w -
        krEqRepMeasureConvolution m w) n z := by
  classical
  let ρ : ℝ × GKEK.Phase d → ℝ := krEqRepMollifier n
  have hρprops := krEqRepMollifier_spec (d := d) n
  let ρδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow (1 : ℝ) (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation (1 : ℝ)⁻¹ (by positivity) z)
  let fδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', f (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let F₁δ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    ∫ z', ρδ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
  let F₂δ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρδ z' ∂volume
  let mδ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ w, ρδ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
  let divF₁δ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d => F₁δ (z.1, GKEK.Phase.mk z.2.q p) i)
        z.2.p (EuclideanSpace.single i 1)
  have hρδ : ρδ = ρ := by
    funext z
    simp [ρδ, GKEK.kineticDilation, krEqRepPhaseMkQp]
  have hρone (z : ℝ × GKEK.Phase d) :
      ρ (GKEK.kineticDilation 1 (by norm_num) z) = ρ z := by
    simp [GKEK.kineticDilation, krEqRepPhaseMkQp]
  have hρsmoothed (z : ℝ × GKEK.Phase d) :
      ρ (GKEK.kineticDilation 1 (by norm_num) z) = ρδ z := by
    rw [hρone, (congrFun hρδ z).symm]
  have hρδOne (z : ℝ × GKEK.Phase d) :
      ρδ (GKEK.kineticDilation 1 (by norm_num) z) = ρδ z := by
    calc
      ρδ (GKEK.kineticDilation 1 (by norm_num) z) =
          ρ (GKEK.kineticDilation 1 (by norm_num) z) := congrFun hρδ _
      _ = ρ z := hρone z
      _ = ρδ z := (congrFun hρδ z).symm
  have hρsmooth : ContDiff ℝ ∞ ρ := (hρprops.2.1)
  have hρcompact : HasCompactSupport ρ := hρprops.1
  have hρnonneg : ∀ z, 0 ≤ ρ z := hρprops.2.2.1
  have hρmass : ∫ z, ρ z ∂volume = 1 := hρprops.2.2.2.1
  have hsmooth := representationSmoothingStep f F₁ F₂ m hf hF₁ hF₂
    hcf hcF₁ hcF₂ hcm heq ρ hρsmooth hρcompact hρnonneg hρmass 1 (by norm_num)
  rcases hsmooth with ⟨hcfδ, hcF₁δ, hcF₂δ, hcmδ, hfδ, hF₁δ, hF₂δ, hmδ,
    heqδ, hfundδ⟩
  have hmove := moveDivergenceOntoKernel F₁δ hF₁δ hcF₁δ
  have hassoc := retardedConvolutionAssociativity ρ hρsmooth hρcompact hρnonneg hρmass
    F₂ F₁ m hF₂ hF₁ hcF₂ hcF₁ hcm
  intro z
  have hassocAt := hassoc z
  obtain ⟨hIdiv, hIvec, hdiv⟩ := hmove z
  obtain ⟨hIscalar, hIscalarR, hscalar⟩ := hassocAt.1
  obtain ⟨hIvecL, hIvecR, hvec⟩ := hassocAt.2.1
  obtain ⟨hImeas, hImeasR, hmeas⟩ := hassocAt.2.2
  have hIdiv' : Integrable (fun z' => krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z') volume := by
    simpa [krEqRepG, divF₁δ] using hIdiv
  have hIvec' : Integrable (fun z' => inner ℝ
      ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
          GKEK.gradQ (fun w => retardedKernel w.1 w.2)
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
        GKEK.gradP (fun w => retardedKernel w.1 w.2)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁δ z')) volume := hIvec
  have hdiv' : (∫ z', krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z' ∂volume) =
      ∫ z', inner ℝ
        ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
            GKEK.gradQ (fun w => retardedKernel w.1 w.2)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
          GKEK.gradP (fun w => retardedKernel w.1 w.2)
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁δ z') ∂volume := by
    simpa [krEqRepG, divF₁δ] using hdiv
  have hIscalar' : Integrable (fun z' => krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z') volume := by
    simpa [krEqRepG, F₂δ, ρδ, hρδ, mul_comm] using hIscalar
  have hIscalarR' : Integrable (fun z' =>
      krEqRepScalarConvolution F₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
        krEqRepMollifier n z') volume := by
    simpa [krEqRepG, krEqRepScalarConvolution] using hIscalarR
  have hscalar' : (∫ z', krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z' ∂volume) =
      ∫ z', krEqRepScalarConvolution F₂
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
          krEqRepMollifier n z' ∂volume := by
    simpa [krEqRepG, krEqRepScalarConvolution, F₂δ, ρδ, hρδ, mul_comm] using hscalar
  have hImeas' : Integrable (fun z' => krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mδ z') volume := by
    simpa [krEqRepG, mδ, ρδ, hρδ] using hImeas
  have hImeasR' : Integrable (fun z' =>
      krEqRepMeasureConvolution m
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
        krEqRepMollifier n z') volume := by
    simpa [krEqRepG, krEqRepMeasureConvolution] using hImeasR
  have hmeas' : (∫ z', krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mδ z' ∂volume) =
      ∫ z', krEqRepMeasureConvolution m
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
          krEqRepMollifier n z' ∂volume := by
    simpa [krEqRepG, krEqRepMeasureConvolution, mδ, ρδ, hρδ] using hmeas
  obtain ⟨hIfund, hfund⟩ := hfundδ z
  have hsource (z' : ℝ × GKEK.Phase d) :
      GKEK.kineticTransport fδ z' - GKEK.lapP fδ z' =
        divF₁δ z' + F₂δ z' - mδ z' := by
    simpa [fδ, F₂δ, mδ, divF₁δ, hρδOne, hρsmoothed] using heqδ z'
  have hsourceFund (z' : ℝ × GKEK.Phase d) :
      GKEK.kineticTransport (fun w =>
        ∫ y, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) w) * ρδ y ∂volume) z' -
        GKEK.lapP (fun w =>
          ∫ y, f (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) w) * ρδ y ∂volume) z' =
        divF₁δ z' + F₂δ z' - mδ z' := by
    simpa [fδ, ρδ] using hsource z'
  have hIsource : Integrable (fun z' => krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
      (divF₁δ z' + F₂δ z' - mδ z')) volume := by
    apply hIfund.congr
    filter_upwards with z'
    exact congrArg (fun a => retardedKernel
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 * a) (hsource z')
  have hfund' : fδ z = ∫ z', krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
        (divF₁δ z' + F₂δ z' - mδ z') ∂volume := by
    calc
      fδ z = groupConvolution (fun w => retardedKernel w.1 w.2)
          (fun w => GKEK.kineticTransport fδ w - GKEK.lapP fδ w) z hIfund := hfund
      _ = ∫ z', retardedKernel
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 *
              (GKEK.kineticTransport fδ z' - GKEK.lapP fδ z') ∂volume := rfl
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z'
        rw [hsourceFund z']
        rfl
  have hIplus : Integrable (fun z' => krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z' +
        krEqRepG (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z') volume :=
    hIdiv'.add hIscalar'
  have hsplit : (∫ z', krEqRepG
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
        (divF₁δ z' + F₂δ z' - mδ z') ∂volume) =
      (∫ z', krEqRepG
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z' ∂volume) +
        (∫ z', krEqRepG
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z' ∂volume) -
        (∫ z', krEqRepG
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mδ z' ∂volume) := by
    calc
      _ = (∫ z', krEqRepG
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z' +
              krEqRepG (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z' ∂volume) -
            ∫ z', krEqRepG
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mδ z' ∂volume := by
          rw [show (fun z' => krEqRepG
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                (divF₁δ z' + F₂δ z' - mδ z')) = fun z' =>
              (krEqRepG (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z' +
                krEqRepG (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z') -
                  krEqRepG (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mδ z' by
                funext z'
                ring]
          exact integral_sub hIplus hImeas'
      _ = _ := by rw [integral_add hIdiv' hIscalar']
  calc
    krEqRepMollification f n z = fδ z := by
      change (∫ y, krEqRepMollifier n y *
        f (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) = _
      dsimp [fδ]
      apply integral_congr_ae
      filter_upwards with y
      change ρ y * f (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) =
        f (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) * ρδ y
      rw [← hρδ]
      ring
    _ = (∫ z', krEqRepG
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divF₁δ z' ∂volume) +
          (∫ z', krEqRepG
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂δ z' ∂volume) -
          (∫ z', krEqRepG
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mδ z' ∂volume) := by
        rw [hfund', hsplit]
    _ = (∫ z', inner ℝ
        ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
            GKEK.gradQ (fun w => retardedKernel w.1 w.2)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
          GKEK.gradP (fun w => retardedKernel w.1 w.2)
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁δ z') ∂volume) +
          (∫ z', krEqRepScalarConvolution F₂
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
              krEqRepMollifier n z' ∂volume) -
          (∫ z', krEqRepMeasureConvolution m
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
              krEqRepMollifier n z' ∂volume) := by rw [hdiv', hscalar', hmeas']
    _ = krEqRepMollification
        (fun w => krEqRepVectorConvolution F₁ w + krEqRepScalarConvolution F₂ w -
          krEqRepMeasureConvolution m w) n z := by
        have hF₁δEq : F₁δ = (fun z =>
            ∫ z', ρ z' • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume) := by
          funext z'
          change (∫ y, ρδ y • F₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z') ∂volume) = _
          apply integral_congr_ae
          filter_upwards with y
          simp only [hρδ]
        have hvec' : (∫ z', inner ℝ
            ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
                GKEK.gradQ (fun w => retardedKernel w.1 w.2)
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
              GKEK.gradP (fun w => retardedKernel w.1 w.2)
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
              (F₁δ z') ∂volume) =
            ∫ z', krEqRepVectorConvolution F₁
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                krEqRepMollifier n z' ∂volume := by
          rw [← hF₁δEq] at hvec
          simpa [krEqRepK₁, krEqRepVectorConvolution, mul_comm] using hvec
        have hIvecR' : Integrable (fun z' => krEqRepVectorConvolution F₁
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
              krEqRepMollifier n z') volume := by
          simpa [krEqRepVectorConvolution, ρ, mul_comm] using hIvecR
        have hlinear :
            (∫ z', krEqRepVectorConvolution F₁
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                  krEqRepMollifier n z' ∂volume) +
              (∫ z', krEqRepScalarConvolution F₂
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                  krEqRepMollifier n z' ∂volume) -
              (∫ z', krEqRepMeasureConvolution m
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                  krEqRepMollifier n z' ∂volume) =
            ∫ z', krEqRepMollifier n z' *
              (krEqRepVectorConvolution F₁
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
                krEqRepScalarConvolution F₂
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) -
                krEqRepMeasureConvolution m
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) ∂volume := by
          calc
            _ = (∫ z', krEqRepVectorConvolution F₁
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                    krEqRepMollifier n z' +
                  krEqRepScalarConvolution F₂
                    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                    krEqRepMollifier n z' ∂volume) -
                ∫ z', krEqRepMeasureConvolution m
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                    krEqRepMollifier n z' ∂volume := by
                  rw [← integral_add hIvecR' hIscalarR']
            _ = ∫ z', (krEqRepVectorConvolution F₁
                    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                      krEqRepMollifier n z' +
                    krEqRepScalarConvolution F₂
                      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                      krEqRepMollifier n z') -
                  krEqRepMeasureConvolution m
                    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                    krEqRepMollifier n z' ∂volume :=
                (integral_sub (hIvecR'.add hIscalarR') hImeasR').symm
            _ = _ := by
              apply integral_congr_ae
              filter_upwards with z'
              ring
        calc
          _ = (∫ z', krEqRepVectorConvolution F₁
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                  krEqRepMollifier n z' ∂volume) +
              (∫ z', krEqRepScalarConvolution F₂
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                  krEqRepMollifier n z' ∂volume) -
              (∫ z', krEqRepMeasureConvolution m
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
                  krEqRepMollifier n z' ∂volume) := by
                rw [hvec']
          _ = ∫ z', krEqRepMollifier n z' *
              (krEqRepVectorConvolution F₁
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
                krEqRepScalarConvolution F₂
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) -
                krEqRepMeasureConvolution m
                  (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) ∂volume := hlinear
          _ = _ := rfl

/-- The retarded representation formula, equation (293)--(296): the whole-space distributional
equation yields the retarded representation. -/
theorem retardedRepresentation {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m] (hcm : IsCompact m.support)
    (heq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m) :
    let g : ℝ × GKEK.Phase d → ℝ := fun w =>
      GKEK.Internal.Regularity.retardedKernel w.1 w.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun w =>
      w.1 • GKEK.gradQ g w + GKEK.gradP g w
    ∀ᵐ z ∂volume,
      ∃ _hI₁ : Integrable (fun z' => inner ℝ
          (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) volume,
      ∃ _hI₂ : Integrable (fun z' =>
          g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume,
      ∃ _hIm : Integrable (fun z' =>
          g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m,
        f z =
          (∫ z', inner ℝ
            (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') ∂volume) +
          (∫ z', g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' ∂volume) -
          (∫ z', g (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) := by
  classical
  dsimp only
  obtain ⟨b, hbf, hbF₁, hbF₂, hbm⟩ :=
    krEqRepDataLowerBound f F₁ F₂ m hcf hcF₁ hcF₂ hcm
  let A : Set (ℝ × GKEK.Phase d) := {z | z.1 ≤ 0}
  have hA : MeasurableSet A := measurableSet_le continuous_fst.measurable measurable_const
  have hAT : A ⊆ {z | z.1 ≤ 0} := fun _ hz => hz
  have hret := retardedConvolutionIntegrability b 0 F₂ F₁ m hF₂ hF₁
    hbF₂ hbF₁ hbm A hA hAT
  have hConvAE : ∀ᵐ z ∂volume,
      Integrable (fun z' => inner ℝ
        (krEqRepK₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z')) volume ∧
      Integrable (fun z' => krEqRepG
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume ∧
      Integrable (fun z' => krEqRepG
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m := by
    have hretAE := hret.2.2.2.2.2.2.2.2.1
    filter_upwards [hretAE] with z hz
    rcases hz with ⟨hI₂, hI₁, hIm⟩
    exact ⟨by simpa [krEqRepK₁] using hI₁,
      by simpa [krEqRepG] using hI₂,
      by simpa [krEqRepG] using hIm⟩
  have hconvLI := krEqRepConvolutionsLocallyIntegrable f F₁ F₂ m
    hF₁ hF₂ hcf hcF₁ hcF₂ hcm
  let R : ℝ × GKEK.Phase d → ℝ := fun z =>
    krEqRepVectorConvolution F₁ z + krEqRepScalarConvolution F₂ z -
      krEqRepMeasureConvolution m z
  have hRLI : LocallyIntegrableOn R Set.univ volume := by
    intro z hz
    change IntegrableAtFilter (fun z => R z) (𝓝[Set.univ] z) volume
    change IntegrableAtFilter (fun z =>
      krEqRepVectorConvolution F₁ z + krEqRepScalarConvolution F₂ z -
        krEqRepMeasureConvolution m z) (𝓝[Set.univ] z) volume
    exact ((hconvLI.2.1 z hz).add (hconvLI.1 z hz)).sub (hconvLI.2.2 z hz)
  have hfmem : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  have hfLI : LocallyIntegrableOn f Set.univ volume :=
    (hfmem.locallyIntegrable (by simp)).locallyIntegrableOn Set.univ
  have hMollEq (n : ℕ) (z : ℝ × GKEK.Phase d) :
      krEqRepMollification f n z = krEqRepMollification R n z := by
    simpa [R] using krEqRepSmoothedIdentity f F₁ F₂ m hf hF₁ hF₂
      hcf hcF₁ hcF₂ hcm heq n z
  let e : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  have hballEq (n : ℕ) :
      f =ᵐ[volume.restrict (Metric.closedBall e (n : ℝ))] R := by
    let K : Set (ℝ × GKEK.Phase d) := Metric.closedBall e (n : ℝ)
    have hK : IsCompact K := by
      exact isCompact_closedBall e (n : ℝ)
    have hKsub : K ⊆ Set.univ := Set.subset_univ K
    have hFA := krEqRepLocalApproximation f hfLI K hK
    have hRA := krEqRepLocalApproximation R hRLI K hK
    have hfK : IntegrableOn f K volume := hfLI.integrableOn_compact_subset hKsub hK
    have hRK : IntegrableOn R K volume := hRLI.integrableOn_compact_subset hKsub hK
    have hdiffInt : Integrable (fun z => |f z - R z|) (volume.restrict K) := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hfK.sub hRK).norm
    have hpointwise (j : ℕ) (z : ℝ × GKEK.Phase d) :
        |f z - R z| ≤
          |krEqRepMollification f j z - f z| +
            |krEqRepMollification R j z - R z| := by
      have h₁ := abs_sub_le (f z) (krEqRepMollification f j z) (R z)
      have h₂ := abs_sub_le (krEqRepMollification f j z)
        (krEqRepMollification R j z) (R z)
      calc
        |f z - R z| ≤
            |f z - krEqRepMollification f j z| +
              |krEqRepMollification f j z - R z| := h₁
        _ ≤ |f z - krEqRepMollification f j z| +
              (|krEqRepMollification f j z - krEqRepMollification R j z| +
                |krEqRepMollification R j z - R z|) :=
          add_le_add (le_refl _) h₂
        _ = |krEqRepMollification f j z - f z| +
              |krEqRepMollification R j z - R z| := by
          rw [hMollEq j z]
          simp [abs_sub_comm]
    have herrorBound (j : ℕ) :
        (∫ z in K, |f z - R z| ∂volume) ≤
          (∫ z in K, |krEqRepMollification f j z - f z| ∂volume) +
            ∫ z in K, |krEqRepMollification R j z - R z| ∂volume := by
      calc
        _ ≤ ∫ z in K,
              (|krEqRepMollification f j z - f z| +
                |krEqRepMollification R j z - R z|) ∂volume :=
          integral_mono_ae hdiffInt ((hFA.1 j).add (hRA.1 j))
            (Filter.Eventually.of_forall (hpointwise j))
        _ = _ := integral_add (hFA.1 j) (hRA.1 j)
    have herrorTendsto : Tendsto (fun j : ℕ =>
        (∫ z in K, |krEqRepMollification f j z - f z| ∂volume) +
          ∫ z in K, |krEqRepMollification R j z - R z| ∂volume)
        atTop (𝓝 0) := by
      simpa using hFA.2.add hRA.2
    have hzero : (∫ z in K, |f z - R z| ∂volume) = 0 := by
      apply le_antisymm
      · exact le_of_tendsto_of_tendsto' tendsto_const_nhds herrorTendsto herrorBound
      · exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    have hzeroAE := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hdiffInt).1 hzero
    filter_upwards [hzeroAE] with z hz
    have hz' : f z - R z = 0 := abs_eq_zero.mp hz
    exact sub_eq_zero.mp hz'
  have hglobalEq : f =ᵐ[volume] R := by
    have hall : ∀ᵐ z ∂volume, ∀ n : ℕ,
        z ∈ Metric.closedBall e (n : ℝ) → f z = R z :=
      ae_all_iff.2 fun n => ae_imp_of_ae_restrict (hballEq n)
    filter_upwards [hall] with z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z e)
    exact hz n (Metric.mem_closedBall.mpr (le_of_lt hn))
  filter_upwards [hglobalEq, hConvAE] with z hzEq hzI
  rcases hzI with ⟨hI₁, hI₂, hIm⟩
  refine ⟨hI₁, hI₂, hIm, ?_⟩
  simpa [R, krEqRepVectorConvolution, krEqRepScalarConvolution,
    krEqRepMeasureConvolution, krEqRepG, krEqRepK₁] using hzEq

end GKEK.Internal.Regularity

end
