/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicPairingLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Density transfer for parabolic comparison tests
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem comparisonDensityTestsUniformMulOn {ι α : Type*}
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
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have hfBound : ‖f x‖ ≤ C := by
    calc
      ‖f x‖ ≤ B := hB x hx
      _ ≤ |B| := le_abs_self B
      _ ≤ C := by dsimp [C]; linarith
  calc
    ‖f x‖ * ‖g₀ x - g n x‖ ≤ C * ‖g₀ x - g n x‖ :=
      mul_le_mul_of_nonneg_right hfBound (norm_nonneg _)
    _ < C * (δ / C) := by
      have hdiff : ‖g₀ x - g n x‖ < δ / C := by
        simpa [dist_eq_norm] using hn x hx
      exact mul_lt_mul_of_pos_left hdiff hC
    _ = δ := by field_simp

private theorem comparisonDensityTestsPairingRestrict {α : Type*}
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

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the
weighted-to-ordinary inequality transfer used in the comparison proof. -/
theorem comparisonDensityTests {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (w r : ℝ × Phase d → ℝ)
    (hw : EssentiallyBoundedOn volume D w) (hr : EssentiallyBoundedOn volume D r)
    (hW : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
      GibbsWeightedParabolicTestPairing .forward D U γ ε w ψ ≤
        ∫ z in D, r z * ψ z ∂(volume.prod (gibbs U ε))) :
    ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      (∀ z, 0 ≤ ψ z) →
      OrdinaryParabolicTestPairing .forward D U γ ε w ψ ≤
        ∫ z in D, r z * ψ z := by
  classical
  intro ψ hψ hψD hψ0
  let K : Set (ℝ × Phase d) := tsupport ψ
  let Kphase : Set (Phase d) := Prod.snd '' K
  let H : Set (ℝ × Phase d) := Set.univ ×ˢ Kphase
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let ρ : ℝ × Phase d → ℝ := fun z => gibbsDensity U ε z.2
  let ρₑ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  have hK : IsCompact K := hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hψD
  have hKphase : IsCompact Kphase := hK.image continuous_snd
  have hKH : K ⊆ H := by
    rintro z hz
    exact ⟨Set.mem_univ z.1, ⟨z, hz, rfl⟩⟩
  have hUcont : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) := by
    exact hLip.continuous.continuousOn.mono (Set.subset_univ _)
  have hProductDensity := weightedTestsEquivalenceProductDensityOnCompactBase
    U ε hε Set.univ hUcont Kphase hKphase (Set.subset_univ _) volume
  have hρH : AEMeasurable ρₑ (μV.restrict H) := by
    change AEMeasurable
      (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2))
      ((volume.prod volume).restrict H)
    simpa [ρₑ, ρ, H, Kphase, μV] using hProductDensity.1
  have hρK : AEMeasurable ρₑ (μV.restrict K) := by
    apply hρH.mono_ac
    exact Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hKH le_rfl)
  have hDensityK : μG.restrict K = (μV.restrict K).withDensity ρₑ := by
    calc
      μG.restrict K = (μG.restrict H).restrict K := by
        rw [Measure.restrict_restrict (μ := μG) (s := K) (t := H) hKmeas]
        exact congrArg (fun S => μG.restrict S) (inter_eq_left.mpr hKH).symm
      _ = ((μV.restrict H).withDensity ρₑ).restrict K := by
        rw [hProductDensity.2]
      _ = ((μV.restrict H).restrict K).withDensity ρₑ :=
        MeasureTheory.restrict_withDensity hKmeas ρₑ
      _ = (μV.restrict K).withDensity ρₑ := by
        congr 1
        rw [Measure.restrict_restrict (μ := μV) (s := K) (t := H) hKmeas]
        exact congrArg (fun S => μV.restrict S) (inter_eq_left.mpr hKH)
  have hρpos (z : ℝ × Phase d) : 0 < ρ z := by
    exact Real.exp_pos _
  have hρfinite : ∀ᵐ z ∂(μV.restrict K), ρₑ z < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hρcont : Continuous ρ := by
    change Continuous (fun z : ℝ × Phase d => Real.exp (-ham U z.2 / ε))
    have hUc : Continuous U := hLip.continuous
    have hq : Continuous (Phase.q : Phase d → Pos d) :=
      WithLp.continuous_fst 2 (Pos d) (Pos d)
    have hp : Continuous (Phase.p : Phase d → Pos d) :=
      WithLp.continuous_snd 2 (Pos d) (Pos d)
    have hham : Continuous (ham U) := by
      change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUc.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    exact Real.continuous_exp.comp ((hham.comp continuous_snd).neg.div_const ε)
  have hψcont : Continuous ψ := hψ.1.continuous
  have hLipD : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U :=
    hLip.locallyLipschitzOn (s := Phase.q '' Prod.snd '' D)
  letI instComparisonDensityTestsFiniteMeasureK : IsFiniteMeasure (μV.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hK.measure_ne_top
  have hleK : μV.restrict K ≤ μV.restrict D := Measure.restrict_mono hKD le_rfl
  have hvolume : (volume : Measure (ℝ × Phase d)) = μV := by
    simpa [μV] using (Measure.volume_eq_prod ℝ (Phase d))
  have hwD : MemLp w ⊤ (μV.restrict D) := by
    rw [← hvolume]
    exact hw
  have hrD : MemLp r ⊤ (μV.restrict D) := by
    rw [← hvolume]
    exact hr
  have hwKmem : MemLp w ⊤ (μV.restrict K) := by
    exact hwD.mono_measure hleK
  have hrKmem : MemLp r ⊤ (μV.restrict K) := by
    exact hrD.mono_measure hleK
  have hwK : Integrable w (μV.restrict K) := hwKmem.integrable (by norm_num)
  have hrK : Integrable r (μV.restrict K) := hrKmem.integrable (by norm_num)
  have hwOn : IntegrableOn w K (μV.restrict D) := by
    change Integrable w ((μV.restrict D).restrict K)
    rw [Measure.restrict_restrict (μ := μV) (s := K) (t := D) hKmeas]
    rw [inter_eq_left.mpr hKD]
    exact hwK
  obtain ⟨vPlus, vMinus, htests, hUniformPlus, hUniformMinus, hpairings⟩ :=
    weightedTestsEquivalenceParabolicPairingLimits U γ ε hγ hε D hD hLipD
      .forward ψ hψ hψD
  have hpairingLimit :=
    hpairings D hD.measurableSet (subset_rfl : D ⊆ D) w hwOn
  let m : ℕ → ℝ × Phase d → ℝ := fun j z => ρ z * vPlus j z
  let F : ℕ → ℝ × Phase d → ℝ := fun j z => r z * m j z
  let G : ℝ × Phase d → ℝ := fun z => r z * ψ z
  have hUniformPlusOn : TendstoUniformlyOn vPlus
      (fun z => ψ z / ρ z) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformly_iff.mp hUniformPlus) δ hδ] with j hj
    intro z hz
    exact hj z
  have hmUniform : TendstoUniformlyOn m ψ atTop K := by
    have hmul := comparisonDensityTestsUniformMulOn K ρ vPlus
      (fun z => ψ z / ρ z) hK hρcont hUniformPlusOn
    have hcancel : (fun z : ℝ × Phase d => ρ z * (ψ z / ρ z)) = ψ := by
      funext z
      field_simp [ne_of_gt (hρpos z)]
    simpa [m, hcancel] using hmul
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψcont.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hCψ : 0 < Cψ := by positivity
  have hmBound : ∀ᶠ j in atTop, ∀ z ∈ K, ‖m j z‖ ≤ Cψ := by
    have hclose := (Metric.tendstoUniformlyOn_iff.1 hmUniform) 1 (by norm_num)
    filter_upwards [hclose] with j hj
    intro z hz
    have hdiff : ‖ψ z - m j z‖ < 1 := by
      simpa [dist_eq_norm] using hj z hz
    have hψbound : ‖ψ z‖ ≤ |Bψ| := le_trans (hBψ z hz) (le_abs_self _)
    calc
      ‖m j z‖ ≤ ‖m j z - ψ z‖ + ‖ψ z‖ := by
        calc
          ‖m j z‖ = ‖(m j z - ψ z) + ψ z‖ := by congr 1; abel
          _ ≤ ‖m j z - ψ z‖ + ‖ψ z‖ := norm_add_le _ _
      _ = ‖ψ z - m j z‖ + ‖ψ z‖ := by rw [norm_sub_rev]
      _ ≤ 1 + |Bψ| := add_le_add hdiff.le hψbound
      _ = Cψ := by dsimp [Cψ]; ring
  have hrKOn : IntegrableOn r K μV := by
    change Integrable r (μV.restrict K)
    exact hrK
  have hFint (j : ℕ) : Integrable (F j) (μV.restrict K) := by
    change IntegrableOn (fun z => r z * m j z) K μV
    exact hrKOn.mul_continuousOn
      ((hρcont.mul (htests j).1.1.continuous).continuousOn) hK
  have hFbound : ∀ᶠ j in atTop, ∀ᵐ z ∂(μV.restrict K),
      ‖F j z‖ ≤ Cψ * ‖r z‖ := by
    filter_upwards [hmBound] with j hj
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    change ‖r z * m j z‖ ≤ Cψ * ‖r z‖
    rw [norm_mul]
    calc
      ‖r z‖ * ‖m j z‖ ≤ ‖r z‖ * Cψ :=
        mul_le_mul_of_nonneg_left (hj z hz) (norm_nonneg _)
      _ = Cψ * ‖r z‖ := by ring
  have hDom : Integrable (fun z => Cψ * ‖r z‖) (μV.restrict K) := by
    simpa [mul_comm] using hrK.norm.const_mul Cψ
  have hmPoint (z : ℝ × Phase d) (hz : z ∈ K) :
      Tendsto (fun j => m j z) atTop (𝓝 (ψ z)) := by
    have hv : Tendsto (fun j => vPlus j z) atTop (𝓝 (ψ z / ρ z)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [(Metric.tendstoUniformly_iff.mp hUniformPlus) δ hδ] with j hj
      simpa [Real.dist_eq, abs_sub_comm] using hj z
    have hmul : Tendsto (fun j => ρ z * vPlus j z) atTop
        (𝓝 (ρ z * (ψ z / ρ z))) := tendsto_const_nhds.mul hv
    have hcancel : ρ z * (ψ z / ρ z) = ψ z := by
      field_simp [ne_of_gt (hρpos z)]
    simpa [m, hcancel] using hmul
  have hFpoint : ∀ᵐ z ∂(μV.restrict K), Tendsto (fun j => F j z) atTop (𝓝 (G z)) := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    have hlim : Tendsto (fun j => r z * m j z) atTop (𝓝 (r z * ψ z)) :=
      tendsto_const_nhds.mul (hmPoint z hz)
    simpa [F, G] using hlim
  have hFintMeas : ∀ j, AEStronglyMeasurable (F j) (μV.restrict K) :=
    fun j => (hFint j).aestronglyMeasurable
  have hIntegralLimit : Tendsto (fun j => ∫ z, F j z ∂(μV.restrict K)) atTop
      (𝓝 (∫ z, G z ∂(μV.restrict K))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun z => Cψ * ‖r z‖)
      (Filter.Eventually.of_forall hFintMeas) hFbound hDom hFpoint
  have hSourceSequence : Tendsto
      (fun j => ∫ z in D, r z * vPlus j z ∂μG) atTop
      (𝓝 (∫ z in D, r z * ψ z ∂μV)) := by
    have hReweight (j : ℕ) :
        (∫ z in D, r z * vPlus j z ∂μG) = ∫ z, F j z ∂(μV.restrict K) := by
      rw [comparisonDensityTestsPairingRestrict μG D K hD.measurableSet r (vPlus j)
        ((htests j).2.2.1)]
      have hrestrict : (μG.restrict K).restrict D = μG.restrict K := by
        rw [Measure.restrict_restrict (μ := μG) (s := D) (t := K) hD.measurableSet]
        exact congrArg (fun S => μG.restrict S) (inter_eq_right.mpr hKD)
      rw [hrestrict, hDensityK, integral_withDensity_eq_integral_toReal_smul₀ hρK hρfinite]
      apply integral_congr_ae
      filter_upwards [] with z
      have htoReal : (ρₑ z).toReal = ρ z := by
        dsimp [ρₑ]
        exact ENNReal.toReal_ofReal (le_of_lt (hρpos z))
      simp only [F, m, htoReal, smul_eq_mul]
      ring
    have hTarget : ∫ z, G z ∂(μV.restrict K) = ∫ z in D, r z * ψ z ∂μV := by
      symm
      rw [comparisonDensityTestsPairingRestrict μV D K hD.measurableSet r ψ subset_rfl]
      have hrestrict : (μV.restrict K).restrict D = μV.restrict K := by
        rw [Measure.restrict_restrict (μ := μV) (s := D) (t := K) hD.measurableSet]
        exact congrArg (fun S => μV.restrict S) (inter_eq_right.mpr hKD)
      rw [hrestrict]
    simpa only [hReweight, hTarget] using hIntegralLimit
  have hIneq (j : ℕ) :
      GibbsWeightedParabolicTestPairing .forward D U γ ε w (vPlus j) ≤
        ∫ z in D, r z * vPlus j z ∂μG := by
    apply hW (vPlus j) (htests j).1
    · exact (htests j).2.2.1.trans hψD
    · intro z
      exact ((htests j).2.2.2.2 z (hψ0 z)).1
  exact le_of_tendsto_of_tendsto hpairingLimit.1 hSourceSequence
    (Filter.Eventually.of_forall hIneq)

end GKEK.Internal.Cauchy

end
