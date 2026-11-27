/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit

import Mathlib.MeasureTheory.Function.L2Space

/-! # Kinetic energy estimate

The kinetic energy estimate. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private theorem eeEnergyOpenCylinderIsOpen {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).1‖)
    exact continuous_norm.comp (continuous_fst.comp (e.continuous.comp continuous_snd))
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).2‖)
    exact continuous_norm.comp (continuous_snd.comp (e.continuous.comp continuous_snd))
  have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hOpen

private theorem eeEnergyTranslatePreimageClosed {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation 1 (by norm_num) z)) ⁻¹'
        GKEK.kineticCylinder R hR z₀ =
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, GKEK.kineticCylinder,
    GKEK.kolmogorovMul, GKEK.kineticDilation, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, one_pow, one_smul, one_mul]
  have hq : z₀.2.ofLp.1 + z.2.ofLp.1 + z.1 • z₀.2.ofLp.2 -
      z₀.2.ofLp.1 - z.1 • z₀.2.ofLp.2 = z.2.ofLp.1 := by
    module
  have htime : z₀.1 + z.1 - z₀.1 = z.1 := by ring
  have hq' : z₀.2.ofLp.1 + z.2.ofLp.1 + z.1 • z₀.2.ofLp.2 -
      z₀.2.ofLp.1 - (z₀.1 + z.1 - z₀.1) • z₀.2.ofLp.2 = z.2.ofLp.1 := by
    rw [htime]
    exact hq
  have hp : z₀.2.ofLp.2 + z.2.ofLp.2 - z₀.2.ofLp.2 = z.2.ofLp.2 := by module
  rw [hq', hp]
  simp only [sub_zero, zero_sub, smul_zero]
  constructor
  · rintro ⟨ht, htop, hqbound, hpbound⟩
    exact ⟨by linarith, by linarith, hqbound, hpbound⟩
  · rintro ⟨ht, htop, hqbound, hpbound⟩
    exact ⟨by linarith, by linarith, hqbound, hpbound⟩

private theorem eeEnergyTranslatePreimageOpen {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation 1 (by norm_num) z)) ⁻¹'
        GKEK.kineticOpenCylinder R hR z₀ =
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, GKEK.kineticOpenCylinder,
    GKEK.kolmogorovMul, GKEK.kineticDilation, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, one_pow, one_smul, one_mul]
  have hq : z₀.2.ofLp.1 + z.2.ofLp.1 + z.1 • z₀.2.ofLp.2 -
      z₀.2.ofLp.1 - z.1 • z₀.2.ofLp.2 = z.2.ofLp.1 := by
    module
  have htime : z₀.1 + z.1 - z₀.1 = z.1 := by ring
  have hq' : z₀.2.ofLp.1 + z.2.ofLp.1 + z.1 • z₀.2.ofLp.2 -
      z₀.2.ofLp.1 - (z₀.1 + z.1 - z₀.1) • z₀.2.ofLp.2 = z.2.ofLp.1 := by
    rw [htime]
    exact hq
  have hp : z₀.2.ofLp.2 + z.2.ofLp.2 - z₀.2.ofLp.2 = z.2.ofLp.2 := by module
  rw [hq', hp]
  simp only [sub_zero, zero_sub, smul_zero]
  constructor
  · rintro ⟨ht, htop, hqbound, hpbound⟩
    exact ⟨by linarith, by linarith, hqbound, hpbound⟩
  · rintro ⟨ht, htop, hqbound, hpbound⟩
    exact ⟨by linarith, by linarith, hqbound, hpbound⟩

private theorem eeEnergyCylinderMeasurable {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder R hR z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem eeEnergyMemLpTranslate {d : ℕ} {p : ℝ≥0∞}
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hΦ : Measurable Φ) {Q₀ Q : Set (ℝ × GKEK.Phase d)}
    (hmap : Measure.map Φ (volume.restrict Q₀) = volume.restrict Q)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f p (volume.restrict Q)) :
    MemLp (fun z => f (Φ z)) p (volume.restrict Q₀) := by
  have hfm : MemLp f p (Measure.map Φ (volume.restrict Q₀)) := by
    rw [hmap]
    exact hf
  exact hfm.comp_of_map hΦ.aemeasurable

private theorem eeEnergyMemLpTranslateVector {d : ℕ} {p : ℝ≥0∞}
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hΦ : Measurable Φ) {Q₀ Q : Set (ℝ × GKEK.Phase d)}
    (hmap : Measure.map Φ (volume.restrict Q₀) = volume.restrict Q)
    (f : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hf : MemLp f p (volume.restrict Q)) :
    MemLp (fun z => f (Φ z)) p (volume.restrict Q₀) := by
  have hfm : MemLp f p (Measure.map Φ (volume.restrict Q₀)) := by
    rw [hmap]
    exact hf
  exact hfm.comp_of_map hΦ.aemeasurable

private theorem eeEnergyTranslateMapVolume {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    Measure.map (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation 1 (by norm_num) z)) volume = volume := by
  simpa [GKEK.kineticDilation] using
    (pullbackMapVolume (d := d) 1 (by norm_num) z₀)

private theorem eeEnergyTranslateMapRestrict {d : ℕ}
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) (hΦ : Measurable Φ)
    (hmap : Measure.map Φ volume = volume)
    {Q₀ Q : Set (ℝ × GKEK.Phase d)} (hpre : Φ ⁻¹' Q = Q₀)
    (hQ : MeasurableSet Q) :
    Measure.map Φ (volume.restrict Q₀) = volume.restrict Q := by
  calc
    Measure.map Φ (volume.restrict Q₀) =
        Measure.map Φ (volume.restrict (Φ ⁻¹' Q)) := by rw [hpre]
    _ = (Measure.map Φ volume).restrict Q :=
      (Measure.restrict_map (μ := volume) hΦ hQ).symm
    _ = volume.restrict Q := by rw [hmap]

set_option linter.style.haveILetI false in
private theorem eeEnergyLocallyIntegrableCoordinate {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) (i : Fin d) :
    LocallyIntegrableOn (fun z => g z i) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hg K hK hKU
  have hfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instEEEnergyCompactMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hfinite⟩
  have hcoord : MemLp (fun z => g z i) 2 (volume.restrict K) := by
    change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (g z))
      2 (volume.restrict K)
    exact hmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hcoord.integrable (by norm_num)

private theorem eeEnergyWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  classical
  have hcoord (g : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hg : GKEK.HasWeakMomentumGradientSpacetimeOn U f g) (i : Fin d) :
      LocallyIntegrableOn (fun z => g z i) U volume :=
    eeEnergyLocallyIntegrableCoordinate hU g hg.2.2.2.1 i
  have hzero (i : Fin d) : ∀ᵐ z ∂volume, z ∈ U → g₁ z i - g₂ z i = 0 := by
    have hloc : LocallyIntegrableOn (fun z => g₁ z i - g₂ z i) U volume :=
      (hcoord g₁ h₁ i).sub (hcoord g₂ h₂ i)
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφsmooth hφcompact hφsupport
    have hφzero : ∀ z, z ∉ tsupport φ → φ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hprodInt (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : LocallyIntegrableOn (fun z => g z i) U volume) :
        Integrable (fun z => g z i * φ z) volume := by
      have hlocprod : LocallyIntegrableOn (fun z => g z i * φ z) U volume :=
        hg.mul_continuousOn hφsmooth.continuous.continuousOn hU.isLocallyClosed
      have hprodK : IntegrableOn (fun z => g z i * φ z) (tsupport φ) volume :=
        hlocprod.integrableOn_compact_subset hφsupport hφcompact
      have hsupp : Function.support (fun z => g z i * φ z) ⊆ tsupport φ := by
        intro z hz
        apply subset_tsupport φ
        apply Function.mem_support.mpr
        intro hzero
        apply hz
        simp [hzero]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
    have hprod₁ := hprodInt g₁ (hcoord g₁ h₁ i)
    have hprod₂ := hprodInt g₂ (hcoord g₂ h₂ i)
    have htest : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφsmooth, hφcompact⟩
    have heq₁ := h₁.2.2.2.2 φ htest hφsupport i
    have heq₂ := h₂.2.2.2.2 φ htest hφsupport i
    have hsetEq : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z in U, g₂ z i * φ z ∂volume := by linarith
    have hwhole₁ : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z, g₁ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwhole₂ : (∫ z in U, g₂ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwholeEq : (∫ z, g₁ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      calc
        _ = ∫ z in U, g₁ z i * φ z ∂volume := hwhole₁.symm
        _ = ∫ z in U, g₂ z i * φ z ∂volume := hsetEq
        _ = ∫ z, g₂ z i * φ z ∂volume := hwhole₂
    have hφInt₁ : Integrable (fun z => φ z * g₁ z i) volume := by
      simpa [mul_comm] using hprod₁
    have hφInt₂ : Integrable (fun z => φ z * g₂ z i) volume := by
      simpa [mul_comm] using hprod₂
    change ∫ z, φ z * (g₁ z i - g₂ z i) ∂volume = 0
    rw [show (fun z => φ z * (g₁ z i - g₂ z i)) =
      (fun z => φ z * g₁ z i - φ z * g₂ z i) by funext z; ring]
    rw [integral_sub hφInt₁ hφInt₂]
    simpa [mul_comm] using (sub_eq_zero.mpr hwholeEq)
  have hcoordAE : ∀ i : Fin d, ∀ᵐ z ∂volume, z ∈ U → g₁ z i = g₂ z i := by
    intro i
    filter_upwards [hzero i] with z hz hzU
    exact sub_eq_zero.mp (hz hzU)
  have hall : ∀ᵐ z ∂volume, ∀ i : Fin d, z ∈ U → g₁ z i = g₂ z i :=
    ae_all_iff.2 hcoordAE
  have hvector : ∀ᵐ z ∂volume, z ∈ U → g₁ z = g₂ z := by
    filter_upwards [hall] with z hz hzU
    ext i
    exact hz i hzU
  exact (ae_restrict_iff' hU.measurableSet).2 hvector

private theorem eeEnergyGradientMul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (f * g) x) =
    g x • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) +
      f x • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  rw [fderiv_mul hf hg]
  simp only [map_add, map_smul]
  ac_rfl

private theorem eeEnergyTransportMul {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun w => f w * g w) z =
      f z * GKEK.kineticTransport g z + g z * GKEK.kineticTransport f z := by
  have htimeMap : ContDiff ℝ ∞ (fun t : ℝ => (t, z.2)) :=
    contDiff_id.prodMk contDiff_const
  have hft : DifferentiableAt ℝ (fun t => f (t, z.2)) z.1 :=
    ((hf.comp htimeMap).differentiable (by norm_num)) z.1
  have hgt : DifferentiableAt ℝ (fun t => g (t, z.2)) z.1 :=
    ((hg.comp htimeMap).differentiable (by norm_num)) z.1
  have hqMap : ContDiff ℝ ∞
      (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    exact contDiff_const.prodMk <| WithLp.contDiff_toLp.comp
      (contDiff_id.prodMk contDiff_const)
  have hfq : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q :=
    ((hf.comp hqMap).differentiable (by norm_num)) z.2.q
  have hgq : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => g (z.1, GKEK.Phase.mk q z.2.p)) z.2.q :=
    ((hg.comp hqMap).differentiable (by norm_num)) z.2.q
  have hgrad := eeEnergyGradientMul
    (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p))
    (fun q : GKEK.Pos d => g (z.1, GKEK.Phase.mk q z.2.p)) z.2.q hfq hgq
  unfold GKEK.kineticTransport GKEK.dT
  have htimeProduct :
      deriv (fun t => (fun w => f w * g w) (t, z.2)) z.1 =
        deriv ((fun t => f (t, z.2)) * (fun t => g (t, z.2))) z.1 := by
    rfl
  rw [htimeProduct, deriv_mul hft hgt]
  have hgradQ : GKEK.gradQ (fun w => f w * g w) z =
      g z • GKEK.gradQ f z + f z • GKEK.gradQ g z := by
    simpa only [GKEK.gradQ, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, WithLp.toLp_ofLp] using hgrad
  rw [hgradQ]
  simp only [inner_add_right, inner_smul_right]
  ring

private theorem eeEnergyNestedCylinder {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) {z₀ : ℝ × GKEK.Phase d} :
    GKEK.kineticCylinder r hr z₀ ⊆
      GKEK.kineticCylinder R (lt_trans hr hrR) z₀ := by
  intro z hz
  change z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < r at hz
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hRpos : 0 < R := lt_trans hr hrR
  have hpos2 : 0 < R + r := by positivity
  have hr2R2 : r ^ 2 < R ^ 2 := by nlinarith [mul_pos hgap hpos2]
  have hpos3 : 0 < R ^ 2 + R * r + r ^ 2 := by positivity
  have hr3R3 : r ^ 3 < R ^ 3 := by nlinarith [mul_pos hgap hpos3]
  change z₀.1 - R ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < R
  refine ⟨?_, hz.2.1, lt_trans hz.2.2.1 hr3R3, lt_trans hz.2.2.2 hrR⟩
  exact (by nlinarith [hr2R2] : z₀.1 - R ^ 2 < z₀.1 - r ^ 2).trans hz.1

private theorem eeEnergyNestedOpenCylinder {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) {z₀ : ℝ × GKEK.Phase d} :
    GKEK.kineticOpenCylinder r hr z₀ ⊆
      GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀ := by
  intro z hz
  change z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < r at hz
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hRpos : 0 < R := lt_trans hr hrR
  have hpos2 : 0 < R + r := by positivity
  have hr2R2 : r ^ 2 < R ^ 2 := by nlinarith [mul_pos hgap hpos2]
  have hpos3 : 0 < R ^ 2 + R * r + r ^ 2 := by positivity
  have hr3R3 : r ^ 3 < R ^ 3 := by nlinarith [mul_pos hgap hpos3]
  change z₀.1 - R ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < R
  refine ⟨?_, hz.2.1, lt_trans hz.2.2.1 hr3R3, lt_trans hz.2.2.2 hrR⟩
  exact (by nlinarith [hr2R2] : z₀.1 - R ^ 2 < z₀.1 - r ^ 2).trans hz.1

set_option linter.style.haveILetI false
set_option maxHeartbeats 400000 in
-- The coercive-limit result carries several nested, definitionally fixed cutoff witnesses.
/-- The kinetic energy estimate. -/
theorem energyEstimate {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℝ, (hr : 0 < r) → (hrR : r < R) →
      ∀ z₀ : ℝ × GKEK.Phase d,
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ)
        (G : ℝ × GKEK.Phase d → GKEK.Pos d),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH R (lt_trans hr hrR) z₀ f →
        GKEK.WeakSubsolutionWithGradient
          (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) A B S f G →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R (lt_trans hr hrR) z₀), 0 ≤ f z) →
        ∫ z in GKEK.kineticCylinder r hr z₀, ‖G z‖ ^ 2 ∂volume ≤
          C * (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
            1 / ((R - r) * r)) *
            ∫ z in GKEK.kineticCylinder R (lt_trans hr hrR) z₀,
              f z ^ 2 + f z * |S z| ∂volume := by
  let hTest := GKEK.Internal.Regularity.energyTerminalTest (d := d) lam Λ
  let Cχ : ℝ := Classical.choose hTest
  let hTest₁ := Classical.choose_spec hTest
  let Cτ : ℝ := Classical.choose hTest₁
  let hTest₂ := Classical.choose_spec hTest₁
  have hCχ : 0 < Cχ := hTest₂.1
  have hCτ : 0 < Cτ := hTest₂.2.1
  rcases GKEK.Internal.Regularity.energyCoerciveLimit (d := d) lam Λ with
    ⟨C₀, hC₀, hcoercive⟩
  let K : ℝ := max (max 1 (2 * Cτ)) (Cχ ^ 2)
  let L : ℝ := max (C₀ * K) 1
  let C : ℝ := if 0 < lam then (2 / lam) * L else 1
  have hKone : 1 ≤ K := by
    dsimp [K]
    exact le_trans (le_max_left (1 : ℝ) (2 * Cτ))
      (le_max_left (max 1 (2 * Cτ)) (Cχ ^ 2))
  have hKtau : 2 * Cτ ≤ K := by
    dsimp [K]
    exact le_trans (le_max_right (1 : ℝ) (2 * Cτ))
      (le_max_left (max 1 (2 * Cτ)) (Cχ ^ 2))
  have hKchi : Cχ ^ 2 ≤ K := by
    dsimp [K]
    exact le_max_right (max 1 (2 * Cτ)) (Cχ ^ 2)
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hKone
  have hLone : 1 ≤ L := le_max_right (C₀ * K) 1
  have hLenergy : C₀ * K ≤ L := le_max_left (C₀ * K) 1
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hLone
  have hCpos : 0 < C := by
    dsimp [C]
    split_ifs with hlam
    · positivity
    · norm_num
  refine ⟨C, hCpos, ?_⟩
  intro r R hr hrR z₀ A B S f G hcoef hH hsub hnonneg
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation 1 (by norm_num) z)
  let Qc : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R (lt_trans hr hrR) zero
  let Qs : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R (lt_trans hr hrR) z₀
  let Uc : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder R (lt_trans hr hrR) zero
  let Us : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀
  let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  let S₀ : ℝ × GKEK.Phase d → ℝ := fun z => S (Φ z)
  let A₀ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
  let B₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => B (Φ z)
  let G₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G (Φ z)
  have hΦmeas : Measurable Φ := by
    change Measurable (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation 1 (by norm_num) z))
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hΦmap : Measure.map Φ volume = volume := by
    simpa [Φ] using eeEnergyTranslateMapVolume (d := d) z₀
  have hpreQ : Φ ⁻¹' Qs = Qc := by
    simpa [Φ, Qs, Qc, zero] using
      eeEnergyTranslatePreimageClosed R (lt_trans hr hrR) z₀
  have hpreU : Φ ⁻¹' Us = Uc := by
    simpa [Φ, Us, Uc, zero] using
      eeEnergyTranslatePreimageOpen R (lt_trans hr hrR) z₀
  have hQsmeas : MeasurableSet Qs := by
    simpa [Qs] using eeEnergyCylinderMeasurable R (lt_trans hr hrR) z₀
  have hQcmeas : MeasurableSet Qc := by
    simpa [Qc, zero] using eeEnergyCylinderMeasurable R (lt_trans hr hrR) zero
  have hmapQ : Measure.map Φ (volume.restrict Qc) = volume.restrict Qs :=
    eeEnergyTranslateMapRestrict Φ hΦmeas hΦmap hpreQ hQsmeas
  rcases hH with ⟨GH, hfH, hGH, hweakH⟩
  have hUsopen : IsOpen Us := by simpa [Us] using hweakH.1
  have hUcopen : IsOpen Uc := by
    simpa [Uc, zero] using eeEnergyOpenCylinderIsOpen R (lt_trans hr hrR)
  have hmapU : Measure.map Φ (volume.restrict Uc) = volume.restrict Us :=
    eeEnergyTranslateMapRestrict Φ hΦmeas hΦmap hpreU hUsopen.measurableSet
  have hcenterCylinder :=
    GKEK.Internal.Regularity.centered_kinetic_cylinder_measure
      (d := d) R (lt_trans hr hrR)
  have hopenEqClosed : volume.restrict Us = volume.restrict Qs := by
    calc
      volume.restrict Us = Measure.map Φ (volume.restrict Uc) := hmapU.symm
      _ = Measure.map Φ (volume.restrict Qc) :=
        congrArg (Measure.map Φ) hcenterCylinder.1
      _ = volume.restrict Qs := hmapQ
  have hQsfinite : volume Qs < (∞ : ℝ≥0∞) := by
    have hmass : volume Qs = volume Qc := by
      calc
        volume Qs = (volume.restrict Qs) univ := by simp
        _ = (Measure.map Φ (volume.restrict Qc)) univ := by rw [hmapQ]
        _ = volume Qc := by
          rw [Measure.map_apply hΦmeas MeasurableSet.univ]
          simp
    rw [hmass]
    exact hcenterCylinder.2
  have hSbound : GKEK.EssentiallyBoundedOn volume Set.univ S :=
    hcoef.2.2.2.2.2.2
  have hSglobal : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hSbound
  have hSsourceTop : MemLp S ⊤ (volume.restrict Qs) :=
    hSglobal.mono_measure Measure.restrict_le_self
  letI instEEEnergySourceFinite : IsFiniteMeasure (volume.restrict Qs) :=
    ⟨by simpa using hQsfinite⟩
  have hSsource : MemLp S 2 (volume.restrict Qs) :=
    hSsourceTop.mono_exponent (by norm_num)
  have hFsourceSq : Integrable (fun z => f z ^ 2) (volume.restrict Qs) := by
    have hmul₀ := hfH.integrable_mul hfH
    have hmul : Integrable (fun z => f z * f z) (volume.restrict Qs) := by
      change Integrable (fun z => f z * f z) (volume.restrict Qs) at hmul₀
      exact hmul₀
    simpa [pow_two] using hmul
  have hFsourceS : Integrable (fun z => f z * |S z|) (volume.restrict Qs) := by
    have hmul := hfH.integrable_mul hSsource.norm
    change Integrable (fun z => f z * |S z|) (volume.restrict Qs) at hmul
    exact hmul
  have hFsource : Integrable (fun z => f z ^ 2 + f z * |S z|)
      (volume.restrict Qs) := hFsourceSq.add hFsourceS
  have hmapF0 : MemLp f₀ 2 (volume.restrict Qc) :=
    eeEnergyMemLpTranslate Φ hΦmeas hmapQ f hfH
  have hmapS0 : MemLp S₀ 2 (volume.restrict Qc) :=
    eeEnergyMemLpTranslate Φ hΦmeas hmapQ S hSsource
  have hGaeSource : G =ᵐ[volume.restrict Qs] GH := by
    rw [← hopenEqClosed]
    exact (eeEnergyWeakGradientUnique hUsopen hweakH hsub.1).symm
  have hGsource : MemLp G 2 (volume.restrict Qs) :=
    (memLp_congr_ae hGaeSource).mpr hGH
  have hmapG0 : MemLp G₀ 2 (volume.restrict Qc) :=
    eeEnergyMemLpTranslateVector Φ hΦmeas hmapQ G hGsource
  have hsubPull := pullbackWeakSubsolutionOn
    (d := d) (ρ := 1) (by norm_num) z₀ Us lam Λ A B S f hcoef G hsub
  have hsub0 : GKEK.WeakSubsolutionWithGradient Uc A₀ B₀ S₀ f₀ G₀ := by
    have hsubPull' : GKEK.WeakSubsolutionWithGradient
        ((fun z => GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation 1 (by norm_num) z)) ⁻¹' Us)
        A₀ B₀ S₀ f₀ G₀ := by
      simpa [A₀, B₀, S₀, f₀, G₀, Φ, GKEK.kineticDilation,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hsubPull
    rw [show (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation 1 (by norm_num) z)) ⁻¹' Us = Uc by
        simpa [Φ] using hpreU] at hsubPull'
    simpa [Uc] using hsubPull'
  have hcoefPull := pullbackCoefficientClass
    (d := d) lam Λ 1 (by norm_num) z₀ A B S hcoef
  have hcoef0 : GKEK.Internal.Regularity.CoefficientClass lam Λ A₀ B₀ S₀ := by
    simpa [A₀, B₀, S₀, Φ, GKEK.kineticDilation, max_self] using hcoefPull
  have hweak0 : GKEK.IsWeakSubsolution Uc A₀ B₀ S₀ f₀ := ⟨G₀, hsub0⟩
  have hGHpull := pullbackWeakMomentumGradientOn
    (d := d) (ρ := 1) (by norm_num) z₀ Us f GH hweakH
  have hGHweak0 : GKEK.HasWeakMomentumGradientSpacetimeOn Uc f₀
      (fun z => 1 • GH (Φ z)) := by
    have hGHpull' : GKEK.HasWeakMomentumGradientSpacetimeOn
        ((fun z => GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation 1 (by norm_num) z)) ⁻¹' Us)
        f₀ (fun z => 1 • GH (Φ z)) := by
      simpa [f₀, Φ, GKEK.kineticDilation, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hGHpull
    rw [show (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation 1 (by norm_num) z)) ⁻¹' Us = Uc by
        simpa [Φ] using hpreU] at hGHpull'
    simpa [Uc] using hGHpull'
  have hmapGH0 : MemLp (fun z => GH (Φ z)) 2 (volume.restrict Qc) := by
    have hGHmap : MemLp GH 2 (Measure.map Φ (volume.restrict Qc)) := by
      rw [hmapQ]
      exact hGH
    exact hGHmap.comp_of_map hΦmeas.aemeasurable
  have hGH0 : GKEK.IsKineticCylinderH R (lt_trans hr hrR) zero f₀ := by
    refine ⟨fun z => 1 • GH (Φ z), hmapF0, ?_, hGHweak0⟩
    simpa using hmapGH0.const_smul (1 : ℝ)
  have hnonnegQ : ∀ᵐ z ∂Measure.map Φ (volume.restrict Qc), 0 ≤ f z := by
    rw [hmapQ]
    exact hnonneg
  have hnonneg0 : ∀ᵐ z ∂volume.restrict Qc, 0 ≤ f₀ z := by
    have h := (Measure.tendsto_ae_map hΦmeas.aemeasurable).eventually hnonnegQ
    simpa [f₀, Function.comp_def] using h
  let hCut := hTest₂.2.2 r R hr hrR
  let χ : ℝ × GKEK.Phase d → ℝ := Classical.choose hCut
  have hEnergyData := hcoercive r R hr hrR A₀ B₀ S₀ f₀ hcoef0 hGH0 hweak0 hnonneg0
  rcases hEnergyData with
    ⟨hχsmooth, hχcompact, hχrange, hχone, hχsupport, hχgrad, hχtransport,
      hTaper, hEnergy⟩
  let Qrc : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr zero
  let Qrs : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  have hpreQr : Φ ⁻¹' Qrs = Qrc := by
    simpa [Φ, Qrs, Qrc, zero] using
      eeEnergyTranslatePreimageClosed r hr z₀
  have hQrsmeas : MeasurableSet Qrs := by
    simpa [Qrs] using eeEnergyCylinderMeasurable r hr z₀
  have hmapQr : Measure.map Φ (volume.restrict Qrc) = volume.restrict Qrs :=
    eeEnergyTranslateMapRestrict Φ hΦmeas hΦmap hpreQr hQrsmeas
  have hsmallSub : Qrs ⊆ Qs := by
    simpa [Qrs, Qs] using eeEnergyNestedCylinder hr hrR (z₀ := z₀)
  have hdelta : 0 < R - r := sub_pos.mpr hrR
  let dinv : ℝ := (R - r)⁻¹
  let b : ℝ := R / ((R - r) * r ^ 2)
  let c : ℝ := 1 / ((R - r) * r)
  let M : ℝ := 1 + dinv ^ 2 + b + c
  let T : ℝ := (R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2
  have hRpos : 0 < R := lt_trans hr hrR
  have hdinv : 0 < dinv := by dsimp [dinv]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hMone : 1 ≤ M := by
    dsimp [M]
    calc
      1 ≤ 1 + dinv ^ 2 := le_add_of_nonneg_right (sq_nonneg dinv)
      _ ≤ 1 + dinv ^ 2 + b := le_add_of_nonneg_right (le_of_lt hb)
      _ ≤ 1 + dinv ^ 2 + b + c := le_add_of_nonneg_right (le_of_lt hc)
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hMone
  have hTidentity : T = c + b := by
    dsimp [T, b, c]
    field_simp [ne_of_gt hdelta, ne_of_gt hr]
  have hTpos : 0 < T := by rw [hTidentity]; positivity
  have hf0SqInt : Integrable (fun z => f₀ z ^ 2) (volume.restrict Qc) := by
    have hmul₀ := hmapF0.integrable_mul hmapF0
    have hmul : Integrable (fun z => f₀ z * f₀ z) (volume.restrict Qc) := by
      change Integrable (fun z => f₀ z * f₀ z) (volume.restrict Qc) at hmul₀
      exact hmul₀
    simpa [pow_two] using hmul
  have hf0SInt : Integrable (fun z => f₀ z * |S₀ z|) (volume.restrict Qc) := by
    have hmul := hmapF0.integrable_mul hmapS0.norm
    change Integrable (fun z => f₀ z * |S₀ z|) (volume.restrict Qc) at hmul
    exact hmul
  have hcutInt := energy_cutoff_rhs_integrable (μ := volume.restrict Qc)
    hχsmooth hχcompact hmapF0 hmapS0
  have hweight (z : ℝ × GKEK.Phase d) :
      |GKEK.kineticTransport (fun w => χ w ^ 2) z| +
        ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2 ≤ K * M := by
    have hχz := hχrange z
    have hχz' : 0 ≤ χ z ∧ χ z ≤ 1 := by
      change 0 ≤ χ z ∧ χ z ≤ 1 at hχz
      exact hχz
    have hχsq : χ z ^ 2 ≤ 1 := by
      calc
        χ z ^ 2 = χ z * χ z := by ring
        _ ≤ χ z * 1 := mul_le_mul_of_nonneg_left hχz'.2 hχz'.1
        _ = χ z := mul_one _
        _ ≤ 1 := hχz'.2
    have hχgrad : ‖GKEK.gradP χ z‖ ≤ Cχ * dinv := by
      have h := hχgrad z
      change ‖GKEK.gradP χ z‖ ≤ Cχ / (R - r) at h
      simpa [dinv, div_eq_mul_inv] using h
    have hgradSq : ‖GKEK.gradP χ z‖ ^ 2 ≤ Cχ ^ 2 * dinv ^ 2 := by
      have hnonneg := norm_nonneg (GKEK.gradP χ z)
      have hbound : 0 ≤ Cχ * dinv := by positivity
      calc
        ‖GKEK.gradP χ z‖ ^ 2 =
            ‖GKEK.gradP χ z‖ * ‖GKEK.gradP χ z‖ := by ring
        _ ≤ (Cχ * dinv) * (Cχ * dinv) :=
          mul_le_mul hχgrad hχgrad hnonneg hbound
        _ = Cχ ^ 2 * dinv ^ 2 := by ring
    have hχtrans : |GKEK.kineticTransport χ z| ≤ Cτ * T := by
      have h := hχtransport z
      change |GKEK.kineticTransport χ z| ≤
        Cτ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2) at h
      simpa [T] using h
    have hmul := eeEnergyTransportMul χ χ hχsmooth hχsmooth z
    have hmul' : GKEK.kineticTransport (fun w => χ w ^ 2) z =
        χ z * GKEK.kineticTransport χ z +
          χ z * GKEK.kineticTransport χ z := by
      simpa only [pow_two] using hmul
    have htransSq : |GKEK.kineticTransport (fun w => χ w ^ 2) z| ≤
        2 * Cτ * T := by
      rw [hmul']
      calc
        |χ z * GKEK.kineticTransport χ z +
            χ z * GKEK.kineticTransport χ z| ≤
            |χ z * GKEK.kineticTransport χ z| +
              |χ z * GKEK.kineticTransport χ z| := abs_add_le _ _
        _ = 2 * (χ z * |GKEK.kineticTransport χ z|) := by
          rw [abs_mul, abs_of_nonneg hχz'.1]
          ring
        _ ≤ 2 * Cτ * T := by
          have hprod : χ z * |GKEK.kineticTransport χ z| ≤ Cτ * T := by
            calc
              χ z * |GKEK.kineticTransport χ z| ≤ χ z * (Cτ * T) :=
                mul_le_mul_of_nonneg_left hχtrans hχz'.1
              _ ≤ 1 * (Cτ * T) :=
                mul_le_mul_of_nonneg_right hχz'.2 (le_of_lt (mul_pos hCτ hTpos))
              _ = Cτ * T := one_mul _
          calc
            2 * (χ z * |GKEK.kineticTransport χ z|) ≤ 2 * (Cτ * T) :=
              mul_le_mul_of_nonneg_left hprod (by norm_num)
            _ = 2 * Cτ * T := by ring
    have hfirst :
        |GKEK.kineticTransport (fun w => χ w ^ 2) z| +
          ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2 ≤
            2 * Cτ * T + Cχ ^ 2 * dinv ^ 2 + 1 := by
      exact add_le_add (add_le_add htransSq hgradSq) hχsq
    have hTscale : 2 * Cτ * T ≤ K * T :=
      mul_le_mul_of_nonneg_right hKtau (le_of_lt hTpos)
    have hDscale : Cχ ^ 2 * dinv ^ 2 ≤ K * dinv ^ 2 :=
      mul_le_mul_of_nonneg_right hKchi (sq_nonneg dinv)
    have hOne : 1 ≤ K := hKone
    calc
      _ ≤ 2 * Cτ * T + Cχ ^ 2 * dinv ^ 2 + 1 := hfirst
      _ ≤ K * T + K * dinv ^ 2 + K := by
        exact add_le_add (add_le_add hTscale hDscale) hOne
      _ = K * M := by
        rw [hTidentity]
        dsimp [M, b, c]
        ring
  have hquadInt := hcutInt.1
  have hquadIntχ := hquadInt
  change Integrable (fun z => f₀ z ^ 2 *
    (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
      ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2)) (volume.restrict Qc) at hquadIntχ
  have hquadMajorInt : Integrable (fun z => (K * M) * f₀ z ^ 2)
      (volume.restrict Qc) := hf0SqInt.const_mul (K * M)
  have hquadIntegralBound :
      ∫ z in Qc, f₀ z ^ 2 *
        (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
          ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume ≤
        ∫ z in Qc, (K * M) * f₀ z ^ 2 ∂volume := by
    apply integral_mono_ae hquadIntχ hquadMajorInt
    filter_upwards [] with z
    calc
      f₀ z ^ 2 *
          (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
            ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ≤
          f₀ z ^ 2 * (K * M) :=
        mul_le_mul_of_nonneg_left (hweight z) (sq_nonneg _)
      _ = (K * M) * f₀ z ^ 2 := by ring
  have hquadBound :
      ∫ z in Qc, f₀ z ^ 2 *
        (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
          ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume ≤
        K * M * ∫ z in Qc, f₀ z ^ 2 ∂volume := by
    calc
      _ ≤ ∫ z in Qc, (K * M) * f₀ z ^ 2 ∂volume := hquadIntegralBound
      _ = K * M * ∫ z in Qc, f₀ z ^ 2 ∂volume := by
        rw [integral_const_mul]
  have hsourceCutBound :
      ∫ z in Qc, χ z ^ 2 * f₀ z * |S₀ z| ∂volume ≤
        ∫ z in Qc, f₀ z * |S₀ z| ∂volume := by
    have hsourceCutIntχ := hcutInt.2
    change Integrable (fun z => χ z ^ 2 * f₀ z * |S₀ z|)
      (volume.restrict Qc) at hsourceCutIntχ
    apply integral_mono_ae hsourceCutIntχ hf0SInt
    filter_upwards [hnonneg0] with z hfz
    have hχz := hχrange z
    have hχz' : 0 ≤ χ z ∧ χ z ≤ 1 := by
      change 0 ≤ χ z ∧ χ z ≤ 1 at hχz
      exact hχz
    have hχsq : χ z ^ 2 ≤ 1 := by
      calc
        χ z ^ 2 = χ z * χ z := by ring
        _ ≤ χ z * 1 := mul_le_mul_of_nonneg_left hχz'.2 hχz'.1
        _ = χ z := mul_one _
        _ ≤ 1 := hχz'.2
    have hsourceNonneg : 0 ≤ f₀ z * |S₀ z| := mul_nonneg hfz (abs_nonneg _)
    calc
      χ z ^ 2 * f₀ z * |S₀ z| = χ z ^ 2 * (f₀ z * |S₀ z|) := by ring
      _ ≤ 1 * (f₀ z * |S₀ z|) := mul_le_mul_of_nonneg_right hχsq hsourceNonneg
      _ = f₀ z * |S₀ z| := one_mul _
  have hI2nonneg : 0 ≤ ∫ z in Qc, f₀ z ^ 2 ∂volume :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => sq_nonneg (f₀ z))
  have hISnonneg : 0 ≤ ∫ z in Qc, f₀ z * |S₀ z| ∂volume :=
    integral_nonneg_of_ae (hnonneg0.mono fun z hz => mul_nonneg hz (abs_nonneg _))
  have hLM : 1 ≤ L * M := by
    calc
      1 ≤ M := hMone
      _ = 1 * M := by ring
      _ ≤ L * M := mul_le_mul_of_nonneg_right hLone (le_of_lt hMpos)
  have hcoefScale : C₀ * (K * M) ≤ L * M := by
    calc
      C₀ * (K * M) = (C₀ * K) * M := by ring
      _ ≤ L * M := mul_le_mul_of_nonneg_right hLenergy (le_of_lt hMpos)
  have hEnergyRhsBound :
      C₀ * (∫ z in Qc, f₀ z ^ 2 *
        (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
          ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume) +
        ∫ z in Qc, χ z ^ 2 * f₀ z * |S₀ z| ∂volume ≤
      L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume := by
    calc
      _ ≤ C₀ * (K * M * ∫ z in Qc, f₀ z ^ 2 ∂volume) +
          ∫ z in Qc, f₀ z * |S₀ z| ∂volume := by
            exact add_le_add (mul_le_mul_of_nonneg_left hquadBound (le_of_lt hC₀))
              hsourceCutBound
      _ ≤ L * M * ∫ z in Qc, f₀ z ^ 2 ∂volume +
          L * M * ∫ z in Qc, f₀ z * |S₀ z| ∂volume := by
            apply add_le_add
            · calc
                C₀ * (K * M * ∫ z in Qc, f₀ z ^ 2 ∂volume) =
                    (C₀ * (K * M)) * ∫ z in Qc, f₀ z ^ 2 ∂volume := by ring
                _ ≤ (L * M) * ∫ z in Qc, f₀ z ^ 2 ∂volume :=
                    mul_le_mul_of_nonneg_right hcoefScale hI2nonneg
                _ = L * M * ∫ z in Qc, f₀ z ^ 2 ∂volume := by ring
            · calc
                ∫ z in Qc, f₀ z * |S₀ z| ∂volume =
                    1 * ∫ z in Qc, f₀ z * |S₀ z| ∂volume := by ring
                _ ≤ (L * M) * ∫ z in Qc, f₀ z * |S₀ z| ∂volume :=
                    mul_le_mul_of_nonneg_right hLM hISnonneg
      _ = L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume := by
            rw [integral_add hf0SqInt hf0SInt]
            ring
  have hGsquareSource : Integrable (fun z => ‖G z‖ ^ 2)
      (volume.restrict Qs) := hGsource.integrable_norm_pow (by norm_num)
  have hGsquareSmall : Integrable (fun z => ‖G z‖ ^ 2)
      (volume.restrict Qrs) :=
    hGsquareSource.mono_measure (Measure.restrict_mono hsmallSub le_rfl)
  have hGsmallMapMeas : AEStronglyMeasurable (fun z => ‖G z‖ ^ 2)
      (Measure.map Φ (volume.restrict Qrc)) := by
    rw [hmapQr]
    exact hGsquareSmall.aestronglyMeasurable
  have hGsmallMap := MeasureTheory.integral_map hΦmeas.aemeasurable hGsmallMapMeas
  have hGsmallIntegral :
      ∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume =
        ∫ z in Qrs, ‖G z‖ ^ 2 ∂volume := by
    calc
      ∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume =
          ∫ z, ‖G (Φ z)‖ ^ 2 ∂volume.restrict Qrc := by
            rfl
      _ = ∫ z, ‖G z‖ ^ 2 ∂Measure.map Φ (volume.restrict Qrc) := hGsmallMap.symm
      _ = ∫ z, ‖G z‖ ^ 2 ∂volume.restrict Qrs := by rw [hmapQr]
      _ = ∫ z in Qrs, ‖G z‖ ^ 2 ∂volume := rfl
  have hsourceMapMeas : AEStronglyMeasurable
      (fun z => f z ^ 2 + f z * |S z|)
      (Measure.map Φ (volume.restrict Qc)) := by
    rw [hmapQ]
    exact hFsource.aestronglyMeasurable
  have hsourceMap := MeasureTheory.integral_map hΦmeas.aemeasurable hsourceMapMeas
  have hsourceIntegral :
      ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume =
        ∫ z in Qs, f z ^ 2 + f z * |S z| ∂volume := by
    calc
      ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume =
          ∫ z, f (Φ z) ^ 2 + f (Φ z) * |S (Φ z)| ∂volume.restrict Qc := by
            rfl
      _ = ∫ z, f z ^ 2 + f z * |S z| ∂Measure.map Φ (volume.restrict Qc) :=
        hsourceMap.symm
      _ = ∫ z, f z ^ 2 + f z * |S z| ∂volume.restrict Qs := by rw [hmapQ]
      _ = ∫ z in Qs, f z ^ 2 + f z * |S z| ∂volume := rfl
  let Gc : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hweak0
  have hGcSub : GKEK.WeakSubsolutionWithGradient Uc A₀ B₀ S₀ f₀ Gc :=
    Classical.choose_spec hweak0
  have hgradAE : G₀ =ᵐ[volume.restrict Uc] Gc :=
    eeEnergyWeakGradientUnique hUcopen hsub0.1 hGcSub.1
  let Urc : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder r hr zero
  have hUrcSub : Urc ⊆ Uc := by
    simpa [Urc, Uc, zero] using eeEnergyNestedOpenCylinder hr hrR (z₀ := zero)
  have hcenterSmall :=
    GKEK.Internal.Regularity.centered_kinetic_cylinder_measure (d := d) r hr
  have hgradAEsmall : G₀ =ᵐ[volume.restrict Qrc] Gc := by
    rw [← hcenterSmall.1]
    exact MeasureTheory.ae_mono (Measure.restrict_mono hUrcSub le_rfl) hgradAE
  have hGcIntegral :
      ∫ z in Qrc, ‖Gc z‖ ^ 2 ∂volume = ∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume := by
    apply integral_congr_ae
    filter_upwards [hgradAEsmall] with z hz
    rw [hz]
  have hcenterEnergyGc :
      (lam / 2) * (∫ z in Qrc, ‖Gc z‖ ^ 2 ∂volume) ≤
        L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume := by
    calc
      (lam / 2) * (∫ z in Qrc, ‖Gc z‖ ^ 2 ∂volume) ≤
          C₀ * (∫ z in Qc, f₀ z ^ 2 *
            (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
              ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume) +
            ∫ z in Qc, χ z ^ 2 * f₀ z * |S₀ z| ∂volume := by
              simpa only [Gc, Qrc] using hEnergy
      _ ≤ L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume := hEnergyRhsBound
  have hcenterEnergy :
      (lam / 2) * (∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume) ≤
        L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume := by
    rw [← hGcIntegral]
    exact hcenterEnergyGc
  have hlam : 0 < lam := hcoef.1
  have hcenterFinal :
      ∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume ≤
        (2 / lam) * L * M * ∫ z in Qs, f z ^ 2 + f z * |S z| ∂volume := by
    have hdiv :
        ((lam / 2) * (∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume)) / (lam / 2) ≤
          (L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume) / (lam / 2) :=
      div_le_div_of_nonneg_right hcenterEnergy (by positivity)
    calc
      ∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume =
          ((lam / 2) * (∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume)) / (lam / 2) := by
            field_simp [ne_of_gt (show 0 < lam / 2 by positivity)]
      _ ≤ (L * M * ∫ z in Qc, f₀ z ^ 2 + f₀ z * |S₀ z| ∂volume) / (lam / 2) := hdiv
      _ = (2 / lam) * L * M * ∫ z in Qs, f z ^ 2 + f z * |S z| ∂volume := by
        rw [hsourceIntegral]
        field_simp [ne_of_gt hlam]
  calc
    ∫ z in Qrs, ‖G z‖ ^ 2 ∂volume =
        ∫ z in Qrc, ‖G₀ z‖ ^ 2 ∂volume := hGsmallIntegral.symm
    _ ≤ (2 / lam) * L * M * ∫ z in Qs, f z ^ 2 + f z * |S z| ∂volume := hcenterFinal
    _ = C * (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
        1 / ((R - r) * r)) *
          ∫ z in Qs, f z ^ 2 + f z * |S z| ∂volume := by
      simp [C, hlam, M, dinv, b, c]

end GKEK.Internal.Regularity

end
