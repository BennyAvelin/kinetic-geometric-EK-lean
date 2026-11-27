/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.SmoothPotentialSequence
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicConjugation
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Parabolic weighted-test pairing limits
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalenceParabolicWeightedTest {d : ℕ}
    (W : Pos d → ℝ) (ε : ℝ) (s : GibbsTestSign)
    (hW : ContDiff ℝ ∞ W) (φ : ℝ × Phase d → ℝ)
    (hφ : IsSmoothCompactTimePhaseTest φ) :
    IsSmoothCompactTimePhaseTest (GibbsWeightedTest W ε s φ) ∧
      tsupport (GibbsWeightedTest W ε s φ) ⊆ tsupport φ := by
  have hq : ContDiff ℝ ∞ (Phase.q : Phase d → Pos d) := WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) := WithLp.contDiff_ofLp.snd
  have hkin : ContDiff ℝ ∞ (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    (hp.norm_sq ℝ).div_const 2
  have hham : ContDiff ℝ ∞ (ham W) := by
    change ContDiff ℝ ∞ (fun x : Phase d => W x.q + ‖x.p‖ ^ 2 / 2)
    exact (hW.comp hq).add hkin
  have hfactor : ContDiff ℝ ∞
      (fun z : ℝ × Phase d => Real.exp (s.exponent * ham W z.2 / ε)) := by
    exact Real.contDiff_exp.comp ((hham.comp contDiff_snd).const_smul s.exponent |>.div_const ε)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ContDiff ℝ ∞ (fun z => φ z * Real.exp (s.exponent * ham W z.2 / ε))
    exact hφ.1.mul hfactor
  · exact hφ.2.mul_right
  · change tsupport (fun z => φ z * Real.exp (s.exponent * ham W z.2 / ε)) ⊆ tsupport φ
    exact tsupport_mul_subset_left

private theorem weightedTestsEquivalenceUniformMulOn {ι α : Type*}
    [Preorder ι] [PseudoMetricSpace α] (K : Set α) (f : α → ℝ) (g : ι → α → ℝ)
    (g₀ : α → ℝ) (hK : IsCompact K) (hf : Continuous f)
    (hg : TendstoUniformlyOn g g₀ atTop K) :
    TendstoUniformlyOn (fun n x => f x * g n x) (fun x => f x * g₀ x) atTop K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let C := |B| + 1
  have hC : 0 < C := by positivity
  apply Metric.tendstoUniformlyOn_iff.2
  intro δ hδ
  have hclose := (Metric.tendstoUniformlyOn_iff.1 hg) (δ / C) (div_pos hδ hC)
  filter_upwards [hclose] with n hn
  intro x hx
  have hfBound : ‖f x‖ ≤ C := by
    calc
      ‖f x‖ ≤ B := hB x hx
      _ ≤ |B| := le_abs_self B
      _ ≤ C := by dsimp [C]; linarith
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  calc
    ‖f x‖ * ‖g₀ x - g n x‖ ≤ C * ‖g₀ x - g n x‖ :=
      mul_le_mul_of_nonneg_right hfBound (norm_nonneg _)
    _ < C * (δ / C) := by
      have hdiff : ‖g₀ x - g n x‖ < δ / C := by
        simpa [dist_eq_norm] using hn x hx
      exact mul_lt_mul_of_pos_left hdiff hC
    _ = δ := by field_simp

private theorem weightedTestsEquivalenceUniformScaleOn {ι α : Type*}
    [Preorder ι] [PseudoMetricSpace α] (K : Set α) (c : ℝ)
    (f : ι → α → ℝ) (f₀ : α → ℝ)
    (hf : TendstoUniformlyOn f f₀ atTop K) :
    TendstoUniformlyOn (fun n x => c * f n x) (fun x => c * f₀ x) atTop K := by
  let C := |c| + 1
  have hC : 0 < C := by positivity
  apply Metric.tendstoUniformlyOn_iff.2
  intro δ hδ
  have hclose := (Metric.tendstoUniformlyOn_iff.1 hf) (δ / C) (div_pos hδ hC)
  filter_upwards [hclose] with n hn
  intro x hx
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  calc
    ‖c‖ * ‖f₀ x - f n x‖ ≤ C * ‖f₀ x - f n x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      dsimp [C]
      linarith [le_abs_self c]
    _ < C * (δ / C) := by
      have hdiff : ‖f₀ x - f n x‖ < δ / C := by
        simpa [dist_eq_norm] using hn x hx
      exact mul_lt_mul_of_pos_left hdiff hC
    _ = δ := by field_simp

private theorem weightedTestsEquivalenceParabolicExpUniformOn {ι α : Type*}
    [Preorder ι] [PseudoMetricSpace α] (K : Set α) (hK : IsCompact K)
    (a : ι → α → ℝ) (a₀ : α → ℝ) (ha : TendstoUniformlyOn a a₀ atTop K)
    (ha₀ : ContinuousOn a₀ K) :
    TendstoUniformlyOn (fun n x => Real.exp (a n x))
      (fun x => Real.exp (a₀ x)) atTop K := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn ha₀
  let B : ℝ := |B₀| + 1
  have hB : 0 < B := by positivity
  have haEvent : ∀ᶠ n in atTop, ∀ x ∈ K, ‖a n x‖ ≤ B := by
    have hclose := (Metric.tendstoUniformlyOn_iff.1 ha) 1 (by norm_num)
    filter_upwards [hclose] with n hn
    intro x hx
    have hdiff : ‖a₀ x - a n x‖ < 1 := by
      simpa [dist_eq_norm] using hn x hx
    have hbase : ‖a₀ x‖ ≤ |B₀| := le_trans (hB₀ x hx) (le_abs_self _)
    calc
      ‖a n x‖ ≤ ‖a n x - a₀ x‖ + ‖a₀ x‖ := by
        calc
          ‖a n x‖ = ‖(a n x - a₀ x) + a₀ x‖ := by congr 1; abel
          _ ≤ ‖a n x - a₀ x‖ + ‖a₀ x‖ := norm_add_le _ _
      _ = ‖a₀ x - a n x‖ + ‖a₀ x‖ := by rw [norm_sub_rev]
      _ ≤ 1 + |B₀| := add_le_add hdiff.le hbase
      _ = B := by dsimp [B]; ring
  have ha₀Bound : ∀ x ∈ K, ‖a₀ x‖ ≤ B := by
    intro x hx
    exact le_trans (hB₀ x hx) (by dsimp [B]; linarith [le_abs_self B₀])
  have ha₀BoundMem : ∀ x ∈ K, a₀ x ∈ Metric.closedBall (0 : ℝ) B := by
    intro x hx
    change dist (a₀ x) 0 ≤ B
    simpa only [dist_zero_right] using ha₀Bound x hx
  have haEventMem : ∀ᶠ n in atTop, ∀ x ∈ K, a n x ∈ Metric.closedBall (0 : ℝ) B := by
    filter_upwards [haEvent] with n hn
    intro x hx
    change dist (a n x) 0 ≤ B
    simpa only [dist_zero_right] using hn x hx
  have hball : IsCompact (Metric.closedBall (0 : ℝ) B) := isCompact_closedBall (0 : ℝ) B
  have hexpUC : UniformContinuousOn Real.exp (Metric.closedBall (0 : ℝ) B) :=
    hball.uniformContinuousOn_of_continuous (s := Metric.closedBall (0 : ℝ) B)
      Real.continuous_exp.continuousOn
  have hExp := UniformContinuousOn.comp_tendstoUniformlyOn_eventually
    haEventMem ha₀BoundMem hexpUC ha
  simpa [Function.comp_def] using hExp

private theorem weightedTestsEquivalenceParabolicPairingRestrict {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] (μ : Measure α)
    (A K : Set α) (hA : MeasurableSet A) (u g : α → ℝ)
    (hSupport : tsupport g ⊆ K) :
    (∫ x in A, u x * g x ∂μ) =
      ∫ x, u x * g x ∂((μ.restrict K).restrict A) := by
  have hzero : ∀ x ∈ A \ (A ∩ K), u x * g x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun hK => hx.2 ⟨hx.1, hK⟩
    have hnot : x ∉ tsupport g := fun h => hxK (hSupport h)
    have hg : g x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [hg]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA
    (by intro x hx; exact hx.1) hzero]
  rw [Measure.restrict_restrict (μ := μ) (s := A) (t := K) hA]

private theorem weightedTestsEquivalenceParabolicGibbsDensityOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d))
    (hLip : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    let ρ : ℝ × Phase d → ℝ≥0∞ :=
      fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
    AEMeasurable ρ ((volume.prod volume).restrict K) ∧
      (volume.prod (gibbs U ε)).restrict K =
        ((volume.prod volume).restrict K).withDensity ρ := by
  classical
  let D₀ : Set (Phase d) := Prod.snd '' D
  let K₀ : Set (Phase d) := Prod.snd '' K
  let H : Set (ℝ × Phase d) := Set.univ ×ˢ K₀
  let ρ : ℝ × Phase d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hK₀ : IsCompact K₀ := hK.image continuous_snd
  have hK₀D₀ : K₀ ⊆ D₀ := by
    rintro x ⟨z, hzK, rfl⟩
    exact ⟨z, hKD hzK, rfl⟩
  have hUcont : ContinuousOn U (Phase.q '' D₀) := by
    exact hLip.continuousOn
  have hDensity := weightedTestsEquivalenceProductDensityOnCompactBase
    U ε hε D₀ hUcont K₀ hK₀ hK₀D₀ volume
  have hKH : K ⊆ H := by
    rintro z hz
    exact ⟨Set.mem_univ z.1, ⟨z, hz, rfl⟩⟩
  have hρH : AEMeasurable ρ ((volume.prod volume).restrict H) := by
    simpa [ρ, H, K₀] using hDensity.1
  have hμHK : (volume.prod volume).restrict K ≤ (volume.prod volume).restrict H :=
    Measure.restrict_mono hKH le_rfl
  have hρK : AEMeasurable ρ ((volume.prod volume).restrict K) :=
    hρH.mono_ac (Measure.absolutelyContinuous_of_le hμHK)
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hμGKH := hDensity.2
  have hDensityK : (volume.prod (gibbs U ε)).restrict K =
      ((volume.prod volume).restrict K).withDensity ρ := by
    calc
      (volume.prod (gibbs U ε)).restrict K =
          ((volume.prod (gibbs U ε)).restrict H).restrict K := by
            rw [Measure.restrict_restrict (μ := volume.prod (gibbs U ε))
              (s := K) (t := H) hKmeas]
            exact congrArg (fun S => (volume.prod (gibbs U ε)).restrict S)
              (inter_eq_left.mpr hKH).symm
      _ = (((volume.prod volume).restrict H).withDensity ρ).restrict K := by
            rw [hμGKH]
      _ = (((volume.prod volume).restrict H).restrict K).withDensity ρ :=
            MeasureTheory.restrict_withDensity hKmeas ρ
      _ = ((volume.prod volume).restrict K).withDensity ρ := by
            rw [Measure.restrict_restrict (μ := volume.prod volume)
              (s := K) (t := H) hKmeas]
            exact congrArg (fun μ => μ.withDensity ρ)
              (congrArg (fun S => (volume.prod volume).restrict S)
                (inter_eq_left.mpr hKH))
  exact ⟨hρK, hDensityK⟩

private theorem weightedTestsEquivalenceParabolicGibbsPairingDensity {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (A K : Set (ℝ × Phase d))
    (hA : MeasurableSet A)
    (hρ : AEMeasurable
      (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2))
      (((volume.prod volume).restrict K).restrict A))
    (hDensity : ((volume.prod (gibbs U ε)).restrict K).restrict A =
      (((volume.prod volume).restrict K).restrict A).withDensity
        (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)))
    (u g : ℝ × Phase d → ℝ) (hg : tsupport g ⊆ K) :
    (∫ z in A, u z * g z ∂(volume.prod (gibbs U ε))) =
      ∫ z, u z * (gibbsDensity U ε z.2 * g z)
        ∂(((volume.prod volume).restrict K).restrict A) := by
  have hνtop : ∀ᵐ z ∂(((volume.prod volume).restrict K).restrict A),
      ENNReal.ofReal (gibbsDensity U ε z.2) < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  rw [weightedTestsEquivalenceParabolicPairingRestrict
    (volume.prod (gibbs U ε)) A K hA u g hg, hDensity,
    integral_withDensity_eq_integral_toReal_smul₀ hρ hνtop]
  apply integral_congr_ae
  filter_upwards [] with z
  have hpos : 0 < gibbsDensity U ε z.2 := by
    simp [gibbsDensity, Real.exp_pos]
  rw [ENNReal.toReal_ofReal (le_of_lt hpos)]
  simp only [smul_eq_mul]
  ring

private theorem weightedTestsEquivalenceParabolicApproximation {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U)
    (φ : ℝ × Phase d → ℝ) (hφ : IsSmoothCompactTimePhaseTest φ)
    (hφD : tsupport φ ⊆ D) :
    ∃ (W : ℕ → Pos d → ℝ) (CW : ℝ)
      (vPlus vMinus : ℕ → ℝ × Phase d → ℝ),
      0 ≤ CW ∧
      (∀ j, ContDiff ℝ ∞ (W j)) ∧
      TendstoUniformlyOn W U atTop (Phase.q '' Prod.snd '' tsupport φ) ∧
      (∀ j x, x ∈ Prod.snd '' tsupport φ → ‖gradient (W j) x.q‖ ≤ CW) ∧
      (∀ᵐ x ∂(volume.restrict (Prod.snd '' tsupport φ)),
        DifferentiableAt ℝ U x.q ∧
          Tendsto (fun j => gradient (W j) x.q) atTop (𝓝 (gradient U x.q))) ∧
      (∀ j, vPlus j = GibbsWeightedTest (W j) ε .positiveExponent φ ∧
        vMinus j = GibbsWeightedTest (W j) ε .negativeExponent φ) ∧
      (∀ j, IsSmoothCompactTimePhaseTest (vPlus j) ∧
        IsSmoothCompactTimePhaseTest (vMinus j) ∧
        tsupport (vPlus j) ⊆ tsupport φ ∧
        tsupport (vMinus j) ⊆ tsupport φ ∧
        ∀ z, 0 ≤ φ z → 0 ≤ vPlus j z ∧ 0 ≤ vMinus j z) ∧
      TendstoUniformly vPlus (fun z => φ z / gibbsDensity U ε z.2) atTop ∧
      TendstoUniformly vMinus (fun z => φ z * gibbsDensity U ε z.2) atTop := by
  classical
  let K : Set (ℝ × Phase d) := tsupport φ
  let Kphase : Set (Phase d) := Prod.snd '' K
  let Q : Set (Pos d) := Phase.q '' Kphase
  have hKcompact : IsCompact K := hφ.2
  have hKphase : IsCompact Kphase := hKcompact.image continuous_snd
  have hKphaseD : Kphase ⊆ Prod.snd '' D := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, hφD hz, rfl⟩
  obtain ⟨W, CW, hCW, hWsmooth, hWuniform, hWgrad, hWgradLimit⟩ :=
    weightedTestsEquivalenceSmoothPotentialSequence U (Prod.snd '' D)
      (isOpenMap_snd D hD) hLip Kphase hKphase hKphaseD
  let Hseq : ℕ → ℝ × Phase d → ℝ := fun j z => ham (W j) z.2
  let H : ℝ × Phase d → ℝ := fun z => ham U z.2
  let aPlus : ℕ → ℝ × Phase d → ℝ := fun j z => ε⁻¹ * Hseq j z
  let aPlus₀ : ℝ × Phase d → ℝ := fun z => ε⁻¹ * H z
  let aMinus : ℕ → ℝ × Phase d → ℝ := fun j z => -(ε⁻¹) * Hseq j z
  let aMinus₀ : ℝ × Phase d → ℝ := fun z => -(ε⁻¹) * H z
  let vPlus : ℕ → ℝ × Phase d → ℝ := fun j =>
    GibbsWeightedTest (W j) ε .positiveExponent φ
  let vMinus : ℕ → ℝ × Phase d → ℝ := fun j =>
    GibbsWeightedTest (W j) ε .negativeExponent φ
  have hq : Continuous (fun z : ℝ × Phase d => z.2.q) :=
    (WithLp.continuous_fst 2 (Pos d) (Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (Pos d) (Pos d)).comp continuous_snd
  have hqMaps : ∀ z ∈ K, z.2.q ∈ Phase.q '' Prod.snd '' D := by
    intro z hz
    exact ⟨z.2, ⟨z, hφD hz, rfl⟩, rfl⟩
  have hUonK : ContinuousOn (fun z : ℝ × Phase d => U z.2.q) K :=
    hLip.continuousOn.comp hq.continuousOn hqMaps
  have hKin : Continuous (fun z : ℝ × Phase d => ‖z.2.p‖ ^ 2 / 2) :=
    ((continuous_norm.comp hp).pow 2).div_const 2
  have hHcont : ContinuousOn H K := by
    change ContinuousOn (fun z => U z.2.q + ‖z.2.p‖ ^ 2 / 2) K
    exact hUonK.add hKin.continuousOn
  have hHuniform : TendstoUniformlyOn Hseq H atTop K := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    have hevent := (Metric.tendstoUniformlyOn_iff.1 hWuniform) δ hδ
    filter_upwards [hevent] with j hj
    intro z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hzq : z.2.q ∈ Q := ⟨z.2, hzphase, rfl⟩
    have hclose := hj z.2.q hzq
    simpa [Hseq, H, ham, dist_eq_norm, norm_sub_rev] using hclose
  have hAplus : TendstoUniformlyOn aPlus aPlus₀ atTop K :=
    weightedTestsEquivalenceUniformScaleOn K ε⁻¹ Hseq H hHuniform
  have hAminus : TendstoUniformlyOn aMinus aMinus₀ atTop K :=
    weightedTestsEquivalenceUniformScaleOn K (-(ε⁻¹)) Hseq H hHuniform
  have hAplusCont : ContinuousOn aPlus₀ K := hHcont.const_smul ε⁻¹
  have hAminusCont : ContinuousOn aMinus₀ K := hHcont.const_smul (-(ε⁻¹))
  have hExpPlus : TendstoUniformlyOn
      (fun j z => Real.exp (Hseq j z / ε))
      (fun z => Real.exp (H z / ε)) atTop K := by
    simpa [aPlus, aPlus₀, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      weightedTestsEquivalenceParabolicExpUniformOn K hKcompact aPlus aPlus₀
        hAplus hAplusCont
  have hExpMinus : TendstoUniformlyOn
      (fun j z => Real.exp (-Hseq j z / ε))
      (fun z => Real.exp (-H z / ε)) atTop K := by
    simpa [aMinus, aMinus₀, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      weightedTestsEquivalenceParabolicExpUniformOn K hKcompact aMinus aMinus₀
        hAminus hAminusCont
  have hPlusOn : TendstoUniformlyOn
      (fun j z => φ z * Real.exp (Hseq j z / ε))
      (fun z => φ z * Real.exp (H z / ε)) atTop K :=
    weightedTestsEquivalenceUniformMulOn K φ (fun j z => Real.exp (Hseq j z / ε))
      (fun z => Real.exp (H z / ε)) hKcompact hφ.1.continuous hExpPlus
  have hMinusOn : TendstoUniformlyOn
      (fun j z => φ z * Real.exp (-Hseq j z / ε))
      (fun z => φ z * Real.exp (-H z / ε)) atTop K :=
    weightedTestsEquivalenceUniformMulOn K φ (fun j z => Real.exp (-Hseq j z / ε))
      (fun z => Real.exp (-H z / ε)) hKcompact hφ.1.continuous hExpMinus
  have hPlusLim : ∀ z, φ z * Real.exp (H z / ε) =
      φ z / gibbsDensity U ε z.2 := by
    intro z
    dsimp [H, gibbsDensity, ham]
    rw [show -(U z.2.q + ‖z.2.p‖ ^ 2 / 2) / ε =
      -((U z.2.q + ‖z.2.p‖ ^ 2 / 2) / ε) by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hMinusLim : ∀ z, φ z * Real.exp (-H z / ε) =
      φ z * gibbsDensity U ε z.2 := by
    intro z
    rfl
  have hGlobalPlus : TendstoUniformly vPlus
      (fun z => φ z / gibbsDensity U ε z.2) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro δ hδ
    have hevent := (Metric.tendstoUniformlyOn_iff.1 hPlusOn) δ hδ
    filter_upwards [hevent] with j hj
    intro z
    by_cases hz : z ∈ K
    · simpa [vPlus, GibbsWeightedTest, GibbsTestSign.exponent, Hseq,
        hPlusLim z] using hj z hz
    · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hz)
      simpa [vPlus, GibbsWeightedTest, GibbsTestSign.exponent, hφz] using hδ
  have hGlobalMinus : TendstoUniformly vMinus
      (fun z => φ z * gibbsDensity U ε z.2) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro δ hδ
    have hevent := (Metric.tendstoUniformlyOn_iff.1 hMinusOn) δ hδ
    filter_upwards [hevent] with j hj
    intro z
    by_cases hz : z ∈ K
    · simpa [vMinus, GibbsWeightedTest, GibbsTestSign.exponent, Hseq,
        hMinusLim z] using hj z hz
    · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hz)
      simpa [vMinus, GibbsWeightedTest, GibbsTestSign.exponent, hφz] using hδ
  have hNonneg : ∀ j z, 0 ≤ φ z → 0 ≤ vPlus j z ∧ 0 ≤ vMinus j z := by
    intro j z hz
    constructor
    · dsimp [vPlus, GibbsWeightedTest]
      exact mul_nonneg hz (le_of_lt (Real.exp_pos _))
    · dsimp [vMinus, GibbsWeightedTest]
      exact mul_nonneg hz (le_of_lt (Real.exp_pos _))
  refine ⟨W, CW, vPlus, vMinus, hCW, hWsmooth, hWuniform, hWgrad,
    hWgradLimit, ?_, ?_, hGlobalPlus, hGlobalMinus⟩
  · intro j
    exact ⟨rfl, rfl⟩
  · intro j
    have hplus := weightedTestsEquivalenceParabolicWeightedTest
      (W j) ε .positiveExponent (hWsmooth j) φ hφ
    have hminus := weightedTestsEquivalenceParabolicWeightedTest
      (W j) ε .negativeExponent (hWsmooth j) φ hφ
    exact ⟨hplus.1, hminus.1, hplus.2, hminus.2, hNonneg j⟩

/-- A step in the proof of item (item:weighted-tests-equivalence): one fixed pair of smooth,
support-preserving, nonnegative parabolic test sequences converges in both operator pairings on
every measurable subset of the open domain. -/
theorem weightedTestsEquivalenceParabolicPairingLimits {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U)
    (direction : KineticOperatorDirection) (φ : ℝ × Phase d → ℝ)
    (hφ : IsSmoothCompactTimePhaseTest φ) (hφD : tsupport φ ⊆ D) :
    ∃ (vPlus vMinus : ℕ → ℝ × Phase d → ℝ),
      (∀ j, IsSmoothCompactTimePhaseTest (vPlus j) ∧
        IsSmoothCompactTimePhaseTest (vMinus j) ∧
        tsupport (vPlus j) ⊆ tsupport φ ∧
        tsupport (vMinus j) ⊆ tsupport φ ∧
        ∀ z, 0 ≤ φ z → 0 ≤ vPlus j z ∧ 0 ≤ vMinus j z) ∧
      TendstoUniformly vPlus (fun z => φ z / gibbsDensity U ε z.2) atTop ∧
      TendstoUniformly vMinus (fun z => φ z * gibbsDensity U ε z.2) atTop ∧
      ∀ A : Set (ℝ × Phase d), MeasurableSet A → A ⊆ D →
        ∀ u : ℝ × Phase d → ℝ,
          IntegrableOn u (tsupport φ) ((volume.prod volume).restrict A) →
          Tendsto (fun j => GibbsWeightedParabolicTestPairing direction A U γ ε u
              (vPlus j)) atTop
            (𝓝 (OrdinaryParabolicTestPairing direction A U γ ε u φ)) ∧
          Tendsto (fun j => OrdinaryParabolicTestPairing direction A U γ ε u
              (vMinus j)) atTop
            (𝓝 (GibbsWeightedParabolicTestPairing direction A U γ ε u φ)) := by
  classical
  obtain ⟨W, CW, vPlus, vMinus, hCW, hWsmooth, hWuniform, hWgrad,
      hWgradLimit, hWrelations, hTests, hUniformPlus, hUniformMinus⟩ :=
    weightedTestsEquivalenceParabolicApproximation U ε hε D hD hLip φ hφ hφD
  refine ⟨vPlus, vMinus, hTests, hUniformPlus, hUniformMinus, ?_⟩
  intro A hA hAD u hu
  let K : Set (ℝ × Phase d) := tsupport φ
  let Kphase : Set (Phase d) := Prod.snd '' K
  let Q : Set (Pos d) := Phase.q '' Kphase
  let Hset : Set (ℝ × Phase d) := Set.univ ×ˢ Kphase
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μK : Measure (ℝ × Phase d) := μV.restrict K
  let ν : Measure (ℝ × Phase d) := μK.restrict A
  let ρ : ℝ × Phase d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  let G : ℝ × Phase d → ℝ := fun z =>
    -dT φ z - gibbsAdjointTestOperator direction U γ ε φ z
  let O : ℝ × Phase d → ℝ := fun z =>
    -dT φ z - spacetimeLebesgueAdjointFor direction U γ ε φ z
  let Gplus : ℕ → ℝ × Phase d → ℝ := fun j z =>
    -dT (vPlus j) z - gibbsAdjointTestOperator direction U γ ε (vPlus j) z
  let Ominus : ℕ → ℝ × Phase d → ℝ := fun j z =>
    -dT (vMinus j) z - spacetimeLebesgueAdjointFor direction U γ ε (vMinus j) z
  let E : ℕ → ℝ × Phase d → ℝ := fun j z =>
    (match direction with
      | .forward => (-1 : ℝ)
      | .adjoint => 1) * (φ z / ε) *
        inner ℝ z.2.p (gradient (W j) z.2.q - gradient U z.2.q)
  let α : ℕ → ℝ × Phase d → ℝ := fun j z =>
    gibbsDensity U ε z.2 * Real.exp (ham (W j) z.2 / ε)
  let β : ℕ → ℝ × Phase d → ℝ := fun j z =>
    Real.exp (-ham (W j) z.2 / ε)
  let Fplus : ℕ → ℝ × Phase d → ℝ := fun j z =>
    u z * (gibbsDensity U ε z.2 * Gplus j z)
  let Fminus : ℕ → ℝ × Phase d → ℝ := fun j z => u z * Ominus j z
  let fplus : ℝ × Phase d → ℝ := fun z => u z * O z
  let fminus : ℝ × Phase d → ℝ := fun z =>
    u z * (gibbsDensity U ε z.2 * G z)
  have hKcompact : IsCompact K := hφ.2
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  have hKsubsetD : K ⊆ D := hφD
  have hKphase : IsCompact Kphase := hKcompact.image continuous_snd
  have hKphaseD : Kphase ⊆ Prod.snd '' D := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, hKsubsetD hz, rfl⟩
  have hDensity := weightedTestsEquivalenceParabolicGibbsDensityOnCompact
    U ε hε D hLip K hKcompact hKsubsetD
  have hρK : AEMeasurable ρ μK := by
    change AEMeasurable
      (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2))
      ((volume.prod volume).restrict K)
    exact hDensity.1
  have hρν : AEMeasurable ρ ν := by
    apply hρK.mono_ac
    exact Measure.absolutelyContinuous_of_le (by
      dsimp [ν, μK]
      exact Measure.restrict_le_self)
  have hDensityν : (μG.restrict K).restrict A = ν.withDensity ρ := by
    change ((volume.prod (gibbs U ε)).restrict K).restrict A =
      (((volume.prod volume).restrict K).restrict A).withDensity ρ
    change ((volume.prod (gibbs U ε)).restrict K).restrict A =
      (((volume.prod volume).restrict K).restrict A).withDensity
        (fun z => ENNReal.ofReal (gibbsDensity U ε z.2))
    rw [hDensity.2, MeasureTheory.restrict_withDensity hA]
  have hνeq : ((μV.restrict A).restrict K) = ν := by
    change ((volume.prod volume).restrict A).restrict K =
      ((volume.prod volume).restrict K).restrict A
    rw [Measure.restrict_restrict (μ := volume.prod volume)
      (s := K) (t := A) hKmeas,
      Measure.restrict_restrict (μ := volume.prod volume)
        (s := A) (t := K) hA]
    exact congrArg (fun S => (volume.prod volume).restrict S) (inter_comm K A)
  have huInt : Integrable u ν := by
    change Integrable u ((μV.restrict A).restrict K) at hu
    rw [hνeq] at hu
    exact hu
  have hbaseData := weightedTestsEquivalenceParabolicOperatorData
    U γ ε hγ hε D hD hLip direction φ hφ hφD
  change Measurable G ∧ Measurable O ∧ tsupport G ⊆ K ∧
    tsupport O ⊆ K ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ᵐ z ∂((volume.prod volume).restrict K),
          ‖G z‖ ≤ C ∧ ‖O z‖ ≤ C at hbaseData
  rcases hbaseData with ⟨hGmeas, hOmeas, hGsupport, hOsupport, hCexists⟩
  obtain ⟨C0, hC0, hbaseBoundsK⟩ := hCexists
  have hbaseBoundsν : ∀ᵐ z ∂ν, ‖G z‖ ≤ C0 ∧ ‖O z‖ ≤ C0 := by
    exact ae_restrict_of_ae hbaseBoundsK
  have hGradProd : ∀ᵐ z : ℝ × Phase d ∂(volume.prod (volume.restrict Kphase)),
      DifferentiableAt ℝ U z.2.q ∧
        Tendsto (fun j => gradient (W j) z.2.q) atTop
          (𝓝 (gradient U z.2.q)) := by
    exact (MeasureTheory.Measure.quasiMeasurePreserving_snd
      (μ := volume) (ν := volume.restrict Kphase)).ae hWgradLimit
  have hprodRestrict : volume.prod (volume.restrict Kphase) =
      (volume.prod volume).restrict Hset := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume) (ν := volume) Set.univ Kphase)
  have hGradH : ∀ᵐ z ∂((volume.prod volume).restrict Hset),
      DifferentiableAt ℝ U z.2.q ∧
        Tendsto (fun j => gradient (W j) z.2.q) atTop
          (𝓝 (gradient U z.2.q)) := by
    rw [← hprodRestrict]
    exact hGradProd
  have hKH : K ⊆ Hset := by
    rintro z hz
    exact ⟨Set.mem_univ z.1, ⟨z, hz, rfl⟩⟩
  have hGradHK := ae_restrict_of_ae hGradH (s := K)
  have hMeasureHK : ((volume.prod volume).restrict Hset).restrict K = μK := by
    change ((volume.prod volume).restrict Hset).restrict K =
      (volume.prod volume).restrict K
    rw [Measure.restrict_restrict (μ := volume.prod volume)
      (s := K) (t := Hset) hKmeas]
    exact congrArg (fun S => (volume.prod volume).restrict S)
      (inter_eq_left.mpr hKH)
  have hGradK : ∀ᵐ z ∂μK,
      DifferentiableAt ℝ U z.2.q ∧
        Tendsto (fun j => gradient (W j) z.2.q) atTop
          (𝓝 (gradient U z.2.q)) := by
    simpa only [hMeasureHK] using hGradHK
  have hGradν := ae_restrict_of_ae hGradK (s := A)
  have hKmemK : ∀ᵐ z ∂μK, z ∈ K := ae_restrict_mem hKmeas
  have hKmemν : ∀ᵐ z ∂ν, z ∈ K := ae_restrict_of_ae hKmemK (s := A)
  have hGradBoundν : ∀ᵐ z ∂ν, ‖gradient U z.2.q‖ ≤ CW := by
    filter_upwards [hGradν, hKmemν] with z hz hzK
    have hnorm := hz.2.norm
    have hevent : ∀ᶠ j in atTop, ‖gradient (W j) z.2.q‖ ∈ Set.Iic CW :=
      Filter.Eventually.of_forall fun j => hWgrad j z.2 ⟨z, hzK, rfl⟩
    have hbound := isClosed_Iic.mem_of_tendsto hnorm hevent
    simpa only [Set.mem_Iic] using hbound
  have hρtoReal : AEMeasurable (fun z => (ρ z).toReal) ν :=
    ENNReal.measurable_toReal.comp_aemeasurable hρν
  have hρeq : (fun z => (ρ z).toReal) =ᵐ[ν]
      (fun z => gibbsDensity U ε z.2) := by
    filter_upwards [] with z
    dsimp [ρ]
    rw [ENNReal.toReal_ofReal (le_of_lt (by
      simp [gibbsDensity, Real.exp_pos]))]
  have hρreal : AEMeasurable (fun z => gibbsDensity U ε z.2) ν :=
    (aemeasurable_congr hρeq).1 hρtoReal
  have hHcont : ContinuousOn (fun z : ℝ × Phase d => ham U z.2) K := by
    have hq : Continuous (fun z : ℝ × Phase d => z.2.q) :=
      (WithLp.continuous_fst 2 (Pos d) (Pos d)).comp continuous_snd
    have hp : Continuous (fun z : ℝ × Phase d => z.2.p) :=
      (WithLp.continuous_snd 2 (Pos d) (Pos d)).comp continuous_snd
    have hqMaps : ∀ z ∈ K, z.2.q ∈ Phase.q '' Prod.snd '' D := by
      intro z hz
      exact ⟨z.2, ⟨z, hKsubsetD hz, rfl⟩, rfl⟩
    have hU : ContinuousOn (fun z : ℝ × Phase d => U z.2.q) K :=
      hLip.continuousOn.comp hq.continuousOn hqMaps
    have hkin : Continuous (fun z : ℝ × Phase d => ‖z.2.p‖ ^ 2 / 2) :=
      ((continuous_norm.comp hp).pow 2).div_const 2
    change ContinuousOn (fun z => U z.2.q + ‖z.2.p‖ ^ 2 / 2) K
    exact hU.add hkin.continuousOn
  obtain ⟨BH0, hBH0⟩ := hKcompact.exists_bound_of_continuousOn hHcont
  let BH : ℝ := |BH0| + 1
  have hBH : 0 ≤ BH := by dsimp [BH]; positivity
  have hHbound : ∀ z ∈ K, ‖ham U z.2‖ ≤ BH := by
    intro z hz
    have h := hBH0 z hz
    calc
      ‖ham U z.2‖ ≤ BH0 := h
      _ ≤ |BH0| := le_abs_self BH0
      _ ≤ BH := by dsimp [BH]; exact le_add_of_nonneg_right (by norm_num)
  have hφcont : Continuous φ := hφ.1.continuous
  obtain ⟨Bφ0, hBφ0⟩ := hKcompact.exists_bound_of_continuousOn hφcont.continuousOn
  let Bφ : ℝ := |Bφ0| + 1
  have hBφ : 0 ≤ Bφ := by dsimp [Bφ]; positivity
  have hφbound : ∀ z ∈ K, ‖φ z‖ ≤ Bφ := by
    intro z hz
    have h := hBφ0 z hz
    calc
      ‖φ z‖ ≤ Bφ0 := h
      _ ≤ |Bφ0| := le_abs_self Bφ0
      _ ≤ Bφ := by dsimp [Bφ]; exact le_add_of_nonneg_right (by norm_num)
  have hpcont : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (Pos d) (Pos d)).comp continuous_snd
  obtain ⟨Bp0, hBp0⟩ := hKcompact.exists_bound_of_continuousOn hpcont.continuousOn
  let Bp : ℝ := |Bp0| + 1
  have hBp : 0 ≤ Bp := by dsimp [Bp]; positivity
  have hpbound : ∀ z ∈ K, ‖z.2.p‖ ≤ Bp := by
    intro z hz
    have h := hBp0 z hz
    calc
      ‖z.2.p‖ ≤ Bp0 := h
      _ ≤ |Bp0| := le_abs_self Bp0
      _ ≤ Bp := by dsimp [Bp]; exact le_add_of_nonneg_right (by norm_num)
  have hPotentialClose : ∀ᶠ j in atTop, ∀ q ∈ Q, ‖W j q - U q‖ < ε := by
    have hevent := (Metric.tendstoUniformlyOn_iff.1 hWuniform) ε hε
    filter_upwards [hevent] with j hj
    intro q hq
    have h := hj q hq
    simpa [dist_eq_norm, norm_sub_rev] using h
  let Bα : ℝ := Real.exp 1
  let Bβ : ℝ := Real.exp (BH / ε + 1)
  have hBα : 0 ≤ Bα := by dsimp [Bα]; positivity
  have hBβ : 0 ≤ Bβ := by dsimp [Bβ]; positivity
  have hαBound : ∀ᶠ j in atTop, ∀ z ∈ K, ‖α j z‖ ≤ Bα := by
    filter_upwards [hPotentialClose] with j hj
    intro z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hzq : z.2.q ∈ Q := ⟨z.2, hzphase, rfl⟩
    have hclose : ‖W j z.2.q - U z.2.q‖ < ε := hj z.2.q hzq
    have hHclose : ‖ham (W j) z.2 - ham U z.2‖ < ε := by
      simpa [ham] using hclose
    have hupper : (ham (W j) z.2 - ham U z.2) / ε ≤ 1 := by
      have hlt : ham (W j) z.2 - ham U z.2 < ε := by
        have := (abs_lt.mp (by simpa [Real.norm_eq_abs] using hHclose)).2
        exact this
      exact (div_le_iff₀ hε).2 (by simpa using le_of_lt hlt)
    have hαeq : α j z = Real.exp ((ham (W j) z.2 - ham U z.2) / ε) := by
      dsimp [α, gibbsDensity]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hαeq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hupper
  have hβBound : ∀ᶠ j in atTop, ∀ z ∈ K, ‖β j z‖ ≤ Bβ := by
    filter_upwards [hPotentialClose] with j hj
    intro z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hzq : z.2.q ∈ Q := ⟨z.2, hzphase, rfl⟩
    have hclose : ‖W j z.2.q - U z.2.q‖ < ε := hj z.2.q hzq
    have hHclose : ‖ham (W j) z.2 - ham U z.2‖ < ε := by
      simpa [ham] using hclose
    have hdiff : (ham U z.2 - ham (W j) z.2) / ε ≤ 1 := by
      have hlt : ham U z.2 - ham (W j) z.2 < ε := by
        have := (abs_lt.mp (by simpa [Real.norm_eq_abs, norm_sub_rev] using hHclose)).2
        exact this
      exact (div_le_iff₀ hε).2 (by simpa using le_of_lt hlt)
    have hHunscaled : -ham U z.2 / ε ≤ BH / ε := by
      have hle : -ham U z.2 ≤ BH := by
        have hnorm := hHbound z hz
        rw [Real.norm_eq_abs] at hnorm
        exact le_trans (neg_le_abs _) (hnorm.trans (le_of_eq rfl))
      exact div_le_div_of_nonneg_right hle (le_of_lt hε)
    have hβarg : -ham (W j) z.2 / ε ≤ BH / ε + 1 := by
      have heq : -ham (W j) z.2 / ε =
          -ham U z.2 / ε + (ham U z.2 - ham (W j) z.2) / ε := by ring
      rw [heq]
      linarith
    dsimp [β]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hβarg
  let CE : ℝ := (Bφ / ε) * Bp * (2 * CW)
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  have hdirectionNorm : ‖(match direction with
      | .forward => (-1 : ℝ)
      | .adjoint => 1)‖ = 1 := by
    cases direction <;> norm_num
  have hEboundPoint : ∀ j z, z ∈ K →
      ‖gradient U z.2.q‖ ≤ CW → ‖E j z‖ ≤ CE := by
    intro j z hz hgradU
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hgradW : ‖gradient (W j) z.2.q‖ ≤ CW := hWgrad j z.2 hzphase
    have hgradDiff :
        ‖gradient (W j) z.2.q - gradient U z.2.q‖ ≤ 2 * CW := by
      calc
        ‖gradient (W j) z.2.q - gradient U z.2.q‖ ≤
            ‖gradient (W j) z.2.q‖ + ‖gradient U z.2.q‖ := norm_sub_le _ _
        _ ≤ CW + CW := add_le_add hgradW hgradU
        _ = 2 * CW := by ring
    have hphiScale : ‖φ z / ε‖ ≤ Bφ / ε := by
      calc
        ‖φ z / ε‖ = ‖φ z‖ / ‖ε‖ := norm_div _ _
        _ = ‖φ z‖ / ε := by simp [Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ Bφ / ε := div_le_div_of_nonneg_right (hφbound z hz) (le_of_lt hε)
    have hinner : ‖inner ℝ z.2.p
        (gradient (W j) z.2.q - gradient U z.2.q)‖ ≤ Bp * (2 * CW) := by
      calc
        ‖inner ℝ z.2.p
            (gradient (W j) z.2.q - gradient U z.2.q)‖ ≤
              ‖z.2.p‖ * ‖gradient (W j) z.2.q - gradient U z.2.q‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bp * (2 * CW) := mul_le_mul (hpbound z hz) hgradDiff
            (norm_nonneg _) hBp
    calc
      ‖E j z‖ =
          ‖(match direction with
            | .forward => (-1 : ℝ)
            | .adjoint => 1)‖ * ‖φ z / ε‖ *
            ‖inner ℝ z.2.p
              (gradient (W j) z.2.q - gradient U z.2.q)‖ := by
            simp [E, norm_mul, mul_assoc]
      _ = 1 * ‖φ z / ε‖ *
          ‖inner ℝ z.2.p
            (gradient (W j) z.2.q - gradient U z.2.q)‖ := by rw [hdirectionNorm]
      _ ≤ 1 * (Bφ / ε) * (Bp * (2 * CW)) := by gcongr
      _ = CE := by dsimp [CE]; ring
  have hEboundNu : ∀ j, ∀ᵐ z ∂ν, ‖E j z‖ ≤ CE := by
    intro j
    filter_upwards [hGradBoundν, hKmemν] with z hgrad hz
    exact hEboundPoint j z hz hgrad
  have hGplusData (j : ℕ) :
      Measurable (Gplus j) ∧ Measurable (fun z => -dT (vPlus j) z -
        spacetimeLebesgueAdjointFor direction U γ ε (vPlus j) z) ∧
      tsupport (Gplus j) ⊆ tsupport (vPlus j) ∧
      tsupport (fun z => -dT (vPlus j) z -
        spacetimeLebesgueAdjointFor direction U γ ε (vPlus j) z) ⊆ tsupport (vPlus j) := by
    have hh := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε D hD
      hLip direction (vPlus j) (hTests j).1
      ((hTests j).2.2.1.trans hφD)
    change Measurable (Gplus j) ∧ Measurable (fun z => -dT (vPlus j) z -
      spacetimeLebesgueAdjointFor direction U γ ε (vPlus j) z) ∧
      tsupport (Gplus j) ⊆ tsupport (vPlus j) ∧ _ ∧ _ at hh
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
  have hOminusData (j : ℕ) :
      Measurable (Ominus j) ∧ Measurable (fun z => -dT (vMinus j) z -
        gibbsAdjointTestOperator direction U γ ε (vMinus j) z) ∧
      tsupport (Ominus j) ⊆ tsupport (vMinus j) ∧
      tsupport (fun z => -dT (vMinus j) z -
        gibbsAdjointTestOperator direction U γ ε (vMinus j) z) ⊆ tsupport (vMinus j) := by
    have hh := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε D hD
      hLip direction (vMinus j) (hTests j).2.1
      ((hTests j).2.2.2.1.trans hφD)
    change Measurable (fun z => -dT (vMinus j) z -
      gibbsAdjointTestOperator direction U γ ε (vMinus j) z) ∧
      Measurable (Ominus j) ∧ _ ∧
      tsupport (Ominus j) ⊆ tsupport (vMinus j) ∧ _ at hh
    exact ⟨hh.2.1, hh.1, hh.2.2.2.1, hh.2.2.1⟩
  have hGplusSupport (j : ℕ) : tsupport (Gplus j) ⊆ K :=
    (hGplusData j).2.2.1 |>.trans (hTests j).2.2.1
  have hOminusSupport (j : ℕ) : tsupport (Ominus j) ⊆ K :=
    (hOminusData j).2.2.1 |>.trans (hTests j).2.2.2.1
  have hGplusMeas (j : ℕ) : Measurable (Gplus j) := (hGplusData j).1
  have hOminusMeas (j : ℕ) : Measurable (Ominus j) := (hOminusData j).1
  have hConjGplus : ∀ j z, DifferentiableAt ℝ U z.2.q →
      gibbsDensity U ε z.2 * Gplus j z = α j z * (O z - E j z) := by
    intro j z hdiff
    have hc := weightedTestsEquivalenceParabolicConjugation U (W j) γ ε hγ hε
      (hWsmooth j) direction φ hφ z hdiff
    rw [← (hWrelations j).1] at hc
    have hpositive : gibbsDensity U ε z.2 *
        (dT (vPlus j) z + gibbsAdjointTestOperator direction U γ ε (vPlus j) z) =
          gibbsDensity U ε z.2 * Real.exp (ham (W j) z.2 / ε) *
            (dT φ z + spacetimeLebesgueAdjointFor direction U γ ε φ z + E j z) := by
      cases direction <;> convert hc.1 using 1
    -- The signs in the pairings are the negatives of the operators in the conjugation formula.
    calc
      gibbsDensity U ε z.2 * Gplus j z =
          -(gibbsDensity U ε z.2 *
            (dT (vPlus j) z + gibbsAdjointTestOperator direction U γ ε (vPlus j) z)) := by
              dsimp [Gplus]
              ring
      _ = -(gibbsDensity U ε z.2 * Real.exp (ham (W j) z.2 / ε) *
            (dT φ z + spacetimeLebesgueAdjointFor direction U γ ε φ z + E j z)) := by
              rw [hpositive]
      _ = α j z * (O z - E j z) := by dsimp [α, O]; ring
  have hConjOminus : ∀ j z, DifferentiableAt ℝ U z.2.q →
      Ominus j z = β j z * (G z + E j z) := by
    intro j z hdiff
    have hc := weightedTestsEquivalenceParabolicConjugation U (W j) γ ε hγ hε
      (hWsmooth j) direction φ hφ z hdiff
    rw [← (hWrelations j).2] at hc
    have hnegative : dT (vMinus j) z +
        spacetimeLebesgueAdjointFor direction U γ ε (vMinus j) z =
          Real.exp (-ham (W j) z.2 / ε) *
            (dT φ z + gibbsAdjointTestOperator direction U γ ε φ z - E j z) := by
      cases direction <;> convert hc.2 using 1
    calc
      Ominus j z =
          -(dT (vMinus j) z +
            spacetimeLebesgueAdjointFor direction U γ ε (vMinus j) z) := by
              dsimp [Ominus]
              ring
      _ = -(Real.exp (-ham (W j) z.2 / ε) *
            (dT φ z + gibbsAdjointTestOperator direction U γ ε φ z - E j z)) := by
              rw [hnegative]
      _ = β j z * (G z + E j z) := by dsimp [β, G]; ring
  have hPairPlus (j : ℕ) :
      GibbsWeightedParabolicTestPairing direction A U γ ε u (vPlus j) =
        ∫ z, Fplus j z ∂ν := by
    unfold GibbsWeightedParabolicTestPairing
    have hρ' : AEMeasurable
        (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2))
        (((volume.prod volume).restrict K).restrict A) := by
      simpa [ν, μK, μV, ρ] using hρν
    have hDensity' : ((volume.prod (gibbs U ε)).restrict K).restrict A =
        (((volume.prod volume).restrict K).restrict A).withDensity
          (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)) := by
      simpa [ν, μK, μV, μG, ρ] using hDensityν
    simpa [Fplus, ν, μV, μK, ρ, Gplus] using
      (weightedTestsEquivalenceParabolicGibbsPairingDensity U ε A K hA hρ'
        hDensity' u (Gplus j) (hGplusSupport j))
  have hPairMinus (j : ℕ) :
      OrdinaryParabolicTestPairing direction A U γ ε u (vMinus j) =
        ∫ z, Fminus j z ∂ν := by
    unfold OrdinaryParabolicTestPairing
    simpa [Fminus, ν, μV, μK, Ominus] using
      (weightedTestsEquivalenceParabolicPairingRestrict μV A K hA u
        (Ominus j) (hOminusSupport j))
  have hOrdinaryBase :
      OrdinaryParabolicTestPairing direction A U γ ε u φ =
        ∫ z, fplus z ∂ν := by
    unfold OrdinaryParabolicTestPairing
    simpa [fplus, ν, μV, μK, O] using
      (weightedTestsEquivalenceParabolicPairingRestrict μV A K hA u O hOsupport)
  have hGibbsBase :
      GibbsWeightedParabolicTestPairing direction A U γ ε u φ =
        ∫ z, fminus z ∂ν := by
    unfold GibbsWeightedParabolicTestPairing
    have hρ' : AEMeasurable
        (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2))
        (((volume.prod volume).restrict K).restrict A) := by
      simpa [ν, μK, μV, ρ] using hρν
    have hDensity' : ((volume.prod (gibbs U ε)).restrict K).restrict A =
        (((volume.prod volume).restrict K).restrict A).withDensity
          (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)) := by
      simpa [ν, μK, μV, μG, ρ] using hDensityν
    simpa [fminus, ν, μV, μK, ρ, G] using
      (weightedTestsEquivalenceParabolicGibbsPairingDensity U ε A K hA hρ'
        hDensity' u G hGsupport)
  have hFplusMeas (j : ℕ) : AEStronglyMeasurable (Fplus j) ν := by
    dsimp [Fplus]
    exact huInt.aestronglyMeasurable.mul
      (hρreal.aestronglyMeasurable.mul (hGplusMeas j).aestronglyMeasurable)
  have hFminusMeas (j : ℕ) : AEStronglyMeasurable (Fminus j) ν := by
    dsimp [Fminus]
    exact huInt.aestronglyMeasurable.mul (hOminusMeas j).aestronglyMeasurable
  let Mplus : ℝ := Bα * (C0 + CE)
  let Mminus : ℝ := Bβ * (C0 + CE)
  have hMplus : 0 ≤ Mplus := by dsimp [Mplus]; positivity
  have hMminus : 0 ≤ Mminus := by dsimp [Mminus]; positivity
  have hFplusBound : ∀ᶠ j : ℕ in atTop,
      ∀ᵐ z ∂ν, ‖Fplus j z‖ ≤ Mplus * ‖u z‖ := by
    filter_upwards [hαBound] with j hαj
    filter_upwards [hbaseBoundsν, hEboundNu j, hGradν, hKmemν]
      with z hbase hErr hgrad hzK
    rcases hgrad with ⟨hdiff, _⟩
    have hcoeff : ‖gibbsDensity U ε z.2 * Gplus j z‖ ≤ Mplus := by
      rw [hConjGplus j z hdiff, norm_mul]
      have hOminusE : ‖O z - E j z‖ ≤ C0 + CE := by
        calc
          ‖O z - E j z‖ ≤ ‖O z‖ + ‖E j z‖ := norm_sub_le _ _
          _ ≤ C0 + CE := add_le_add hbase.2 hErr
      calc
        ‖α j z‖ * ‖O z - E j z‖ ≤ Bα * (C0 + CE) :=
          mul_le_mul (hαj z hzK) hOminusE (norm_nonneg _) hBα
        _ = Mplus := by rfl
    calc
      ‖Fplus j z‖ = ‖u z‖ * ‖gibbsDensity U ε z.2 * Gplus j z‖ := by
        simp [Fplus, norm_mul]
      _ ≤ ‖u z‖ * Mplus := mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
      _ = Mplus * ‖u z‖ := by ring
  have hFminusBound : ∀ᶠ j : ℕ in atTop,
      ∀ᵐ z ∂ν, ‖Fminus j z‖ ≤ Mminus * ‖u z‖ := by
    filter_upwards [hβBound] with j hβj
    filter_upwards [hbaseBoundsν, hEboundNu j, hGradν, hKmemν]
      with z hbase hErr hgrad hzK
    rcases hgrad with ⟨hdiff, _⟩
    have hcoeff : ‖Ominus j z‖ ≤ Mminus := by
      rw [hConjOminus j z hdiff, norm_mul]
      have hGplusE : ‖G z + E j z‖ ≤ C0 + CE := by
        calc
          ‖G z + E j z‖ ≤ ‖G z‖ + ‖E j z‖ := norm_add_le _ _
          _ ≤ C0 + CE := add_le_add hbase.1 hErr
      calc
        ‖β j z‖ * ‖G z + E j z‖ ≤ Bβ * (C0 + CE) :=
          mul_le_mul (hβj z hzK) hGplusE (norm_nonneg _) hBβ
        _ = Mminus := by rfl
    calc
      ‖Fminus j z‖ = ‖u z‖ * ‖Ominus j z‖ := by simp [Fminus, norm_mul]
      _ ≤ ‖u z‖ * Mminus := mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
      _ = Mminus * ‖u z‖ := by ring
  have hMajorPlus : Integrable (fun z => Mplus * ‖u z‖) ν := by
    simpa [mul_comm] using huInt.norm.const_mul Mplus
  have hMajorMinus : Integrable (fun z => Mminus * ‖u z‖) ν := by
    simpa [mul_comm] using huInt.norm.const_mul Mminus
  have hEzero : ∀ᵐ z ∂ν, Tendsto (fun j => E j z) atTop (𝓝 0) := by
    filter_upwards [hGradν] with z hgrad
    have hgradDiff : Tendsto
        (fun j => gradient (W j) z.2.q - gradient U z.2.q) atTop (𝓝 0) := by
      simpa using hgrad.2.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => gradient U z.2.q) atTop (𝓝 (gradient U z.2.q)))
    have hinner : Tendsto
        (fun j => inner ℝ z.2.p
          (gradient (W j) z.2.q - gradient U z.2.q)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => z.2.p) atTop (𝓝 z.2.p)).inner hgradDiff
    simpa [E, mul_assoc] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hinner))
  have hρexp (z : ℝ × Phase d) :
      gibbsDensity U ε z.2 * Real.exp (ham U z.2 / ε) = 1 := by
    simp only [gibbsDensity, ← Real.exp_add]
    rw [show -ham U z.2 / ε + ham U z.2 / ε = 0 by ring, Real.exp_zero]
  have hαTendsto (z : ℝ × Phase d) (hz : z ∈ K) :
      Tendsto (fun j => α j z) atTop (𝓝 1) := by
    have hq : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hWpoint : Tendsto (fun j => W j z.2.q) atTop (𝓝 (U z.2.q)) :=
      hWuniform.tendsto_at hq
    have hHpoint : Tendsto (fun j => ham (W j) z.2) atTop (𝓝 (ham U z.2)) := by
      simpa [ham] using hWpoint.add_const (‖z.2.p‖ ^ 2 / 2)
    have hHscaled : Tendsto (fun j => ham (W j) z.2 / ε) atTop
        (𝓝 (ham U z.2 / ε)) :=
      (continuous_id.div_const ε).continuousAt.tendsto.comp hHpoint
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hHscaled
    simpa [α, hρexp z] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => gibbsDensity U ε z.2)
        atTop (𝓝 (gibbsDensity U ε z.2))).mul hexp
  have hβTendsto (z : ℝ × Phase d) (hz : z ∈ K) :
      Tendsto (fun j => β j z) atTop (𝓝 (gibbsDensity U ε z.2)) := by
    have hq : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hWpoint : Tendsto (fun j => W j z.2.q) atTop (𝓝 (U z.2.q)) :=
      hWuniform.tendsto_at hq
    have hHpoint : Tendsto (fun j => ham (W j) z.2) atTop (𝓝 (ham U z.2)) := by
      simpa [ham] using hWpoint.add_const (‖z.2.p‖ ^ 2 / 2)
    have hHscaled : Tendsto (fun j => -ham (W j) z.2 / ε) atTop
        (𝓝 (-ham U z.2 / ε)) :=
      (continuous_neg.div_const ε).continuousAt.tendsto.comp hHpoint
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hHscaled
    change Tendsto (fun j => Real.exp (-ham (W j) z.2 / ε)) atTop
      (𝓝 (Real.exp (-ham U z.2 / ε))) at hexp
    simpa [β, gibbsDensity] using hexp
  have hFplusPoint : ∀ᵐ z ∂ν,
      Tendsto (fun j => Fplus j z) atTop (𝓝 (fplus z)) := by
    filter_upwards [hGradν, hKmemν, hEzero] with z hgrad hz hEtend
    have hOminusE : Tendsto (fun j => O z - E j z) atTop (𝓝 (O z)) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => O z) atTop (𝓝 (O z))).sub hEtend
    have hcoeff : Tendsto
        (fun j => gibbsDensity U ε z.2 * Gplus j z) atTop (𝓝 (O z)) := by
      have hprod : Tendsto (fun j => α j z * (O z - E j z)) atTop (𝓝 (O z)) := by
        simpa using (hαTendsto z hz).mul hOminusE
      have heq : (fun j => gibbsDensity U ε z.2 * Gplus j z) =
          fun j => α j z * (O z - E j z) := by
        funext j
        exact hConjGplus j z hgrad.1
      rw [heq]
      exact hprod
    have huConst : Tendsto (fun _ : ℕ => u z) atTop (𝓝 (u z)) := tendsto_const_nhds
    simpa [Fplus, fplus] using huConst.mul hcoeff
  have hFminusPoint : ∀ᵐ z ∂ν,
      Tendsto (fun j => Fminus j z) atTop (𝓝 (fminus z)) := by
    filter_upwards [hGradν, hKmemν, hEzero] with z hgrad hz hEtend
    have hGplusE : Tendsto (fun j => G z + E j z) atTop (𝓝 (G z)) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => G z) atTop (𝓝 (G z))).add hEtend
    have hcoeff : Tendsto (fun j => Ominus j z) atTop
        (𝓝 (gibbsDensity U ε z.2 * G z)) := by
      have hprod : Tendsto (fun j => β j z * (G z + E j z)) atTop
          (𝓝 (gibbsDensity U ε z.2 * G z)) := by
        simpa using (hβTendsto z hz).mul hGplusE
      have heq : (fun j => Ominus j z) = fun j => β j z * (G z + E j z) := by
        funext j
        exact hConjOminus j z hgrad.1
      rw [heq]
      exact hprod
    have huConst : Tendsto (fun _ : ℕ => u z) atTop (𝓝 (u z)) := tendsto_const_nhds
    simpa [Fminus, fminus] using huConst.mul hcoeff
  have hFplusTendsto : Tendsto (fun j => ∫ z, Fplus j z ∂ν) atTop
      (𝓝 (∫ z, fplus z ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (bound := fun z => Mplus * ‖u z‖) (F := Fplus) (f := fplus)
      (Filter.Eventually.of_forall hFplusMeas) hFplusBound hMajorPlus hFplusPoint
  have hFminusTendsto : Tendsto (fun j => ∫ z, Fminus j z ∂ν) atTop
      (𝓝 (∫ z, fminus z ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (bound := fun z => Mminus * ‖u z‖) (F := Fminus) (f := fminus)
      (Filter.Eventually.of_forall hFminusMeas) hFminusBound hMajorMinus hFminusPoint
  refine ⟨?_, ?_⟩
  · simpa only [hOrdinaryBase] using
      (Filter.Tendsto.congr'
        (Filter.Eventually.of_forall fun j => (hPairPlus j).symm) hFplusTendsto)
  · simpa only [hGibbsBase] using
      (Filter.Tendsto.congr'
        (Filter.Eventually.of_forall fun j => (hPairMinus j).symm) hFminusTendsto)

end GKEK.Internal.Cauchy

end
