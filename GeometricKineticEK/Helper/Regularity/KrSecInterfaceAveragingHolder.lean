/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmB
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.ChartRadius
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.OpenChartCover
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.GlueCharts
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.NearbyPairChart
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.BoundsOfNearbyPairs

/-! # Strict-pair Hölder estimate for averaging solutions -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private def averagingHolderChartMap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)

private noncomputable def averagingHolderChartUnmap {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kineticDilation h⁻¹ (by positivity)
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)

private theorem averagingHolderDilationComp {d : ℕ} (h : ℝ) (hh : 0 < h)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation h hh (GKEK.kineticDilation 2 (by norm_num) z) =
      GKEK.kineticDilation (2 * h) (by positivity) z := by
  ext
  · simp only [GKEK.kineticDilation]
    ring
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · change h ^ 3 • (2 ^ 3 • WithLp.fst z.2) = (2 * h) ^ 3 • WithLp.fst z.2
      rw [smul_smul]
      congr 1
      ring
    · change h • (2 • WithLp.snd z.2) = (2 * h) • WithLp.snd z.2
      rw [smul_smul]
      congr 1
      ring

private theorem averagingHolderChartImage {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (2 * h) (by positivity) a =
      averagingHolderChartMap h hh a ''
        GKEK.kineticCylinder (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) zero
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) zero
  have hzero : GKEK.kolmogorovLeftTranslate zero = id := by
    funext z
    apply Prod.ext
    · simp [zero, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul, zero,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, zero_add, add_zero, smul_zero]
      exact Prod.eta z.2.ofLp
  have hunit := (GKEK.Internal.Regularity.cylinders (d := d) 2 (by norm_num) zero).2.2.1
  have hunit' : Q₂ = GKEK.kineticDilation 2 (by norm_num) '' Q₁ := by
    simpa [Q₁, Q₂, hzero] using hunit
  have houter := (GKEK.Internal.Regularity.cylinders (d := d) (2 * h)
    (by positivity) a).2.2.1
  have hcomp : ∀ z, averagingHolderChartMap h hh a
      (GKEK.kineticDilation 2 (by norm_num) z) =
        GKEK.kolmogorovLeftTranslate a
          (GKEK.kineticDilation (2 * h) (by positivity) z) := by
    intro z
    simp only [averagingHolderChartMap, GKEK.kolmogorovLeftTranslate]
    rw [averagingHolderDilationComp h hh z]
  calc
    GKEK.kineticCylinder (2 * h) (by positivity) a =
        GKEK.kolmogorovLeftTranslate a ''
          (GKEK.kineticDilation (2 * h) (by positivity) '' Q₁) := houter
    _ = (fun z => GKEK.kolmogorovLeftTranslate a
          (GKEK.kineticDilation (2 * h) (by positivity) z)) '' Q₁ :=
            Set.image_image _ _ _
    _ = averagingHolderChartMap h hh a '' Q₂ := by
          rw [hunit', Set.image_image]
          apply Set.image_congr
          intro z hz
          exact (hcomp z).symm

private theorem averagingHolderMulCancelRight {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul a (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd]
    apply Prod.ext
    · change WithLp.fst a.2 +
        (-WithLp.fst a.2 + a.1 • WithLp.snd a.2 + WithLp.fst z.2 +
          z.1 • -WithLp.snd a.2) +
          (-a.1 + z.1) • WithLp.snd a.2 = WithLp.fst z.2
      module
    · change WithLp.snd a.2 + (-WithLp.snd a.2 + WithLp.snd z.2) =
        WithLp.snd z.2
      module

private theorem averagingHolderMulCancelLeft {d : ℕ} (a z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) (GKEK.kolmogorovMul a z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst a.2 + a.1 • WithLp.snd a.2 +
        (WithLp.fst a.2 + WithLp.fst z.2 + z.1 • WithLp.snd a.2) -
          (a.1 + z.1) • WithLp.snd a.2 = WithLp.fst z.2
      module
    · rfl

private theorem averagingHolderChartInverse {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a z : ℝ × GKEK.Phase d) :
    averagingHolderChartMap h hh a (averagingHolderChartUnmap h hh a z) = z ∧
      averagingHolderChartUnmap h hh a (averagingHolderChartMap h hh a z) = z := by
  constructor
  · change GKEK.kolmogorovMul a
      (GKEK.kineticDilation h hh
        (GKEK.kineticDilation h⁻¹ (by positivity)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))) = z
    calc
      _ = GKEK.kolmogorovMul a
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) := by
            congr 1
            exact (GKEK.Internal.Regularity.cylinders (d := d) h hh a).2.1
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) |>.1
      _ = z := averagingHolderMulCancelRight a z
  · simp only [averagingHolderChartUnmap, averagingHolderChartMap]
    change GKEK.kineticDilation h⁻¹ (by positivity)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv a)
        (GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z))) = z
    rw [averagingHolderMulCancelLeft]
    exact (GKEK.Internal.Regularity.cylinders (d := d) h hh a).2.1 z |>.2

private theorem averagingHolderChartOpenSubset {d : ℕ} (R h : ℝ)
    (hR : 0 < R) (hh : 0 < h) (z₀ a : ℝ × GKEK.Phase d)
    (hchart : GKEK.kineticCylinder (2 * h) (by positivity) a ⊆
      GKEK.kineticCylinder R hR z₀) :
    ∀ z ∈ GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0),
      averagingHolderChartMap h hh a z ∈ GKEK.kineticOpenCylinder R hR z₀ := by
  intro z hz
  have hzClosed : z ∈ GKEK.kineticCylinder (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
    simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨ht, htop, hq, hp⟩
    exact ⟨ht, le_of_lt htop, hq, hp⟩
  have himage : averagingHolderChartMap h hh a z ∈
      GKEK.kineticCylinder (2 * h) (by positivity) a := by
    rw [averagingHolderChartImage h hh a]
    exact ⟨z, hzClosed, rfl⟩
  have hclosed := hchart himage
  have haChart : a ∈ GKEK.kineticCylinder (2 * h) (by positivity) a := by
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq]
    constructor
    · nlinarith [sq_pos_of_pos hh]
    · refine ⟨le_rfl, ?_, ?_⟩ <;> simp [hh]
  have haOuter := hchart haChart
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    Set.mem_ofPred_eq] at hclosed haOuter ⊢
  rcases hclosed with ⟨hbottom, htop, hq, hp⟩
  rcases haOuter with ⟨_, haTop, _, _⟩
  refine ⟨hbottom, ?_, hq, hp⟩
  have htimeMap : (averagingHolderChartMap h hh a z).1 = a.1 + h ^ 2 * z.1 := by
    simp [averagingHolderChartMap, GKEK.kolmogorovMul, GKEK.kineticDilation]
  rw [htimeMap]
  have hzTop : z.1 < 0 := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hz.2.1
  have hshift : h ^ 2 * z.1 < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hzTop
  linarith

private theorem averagingHolderPartialZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem averagingHolderGradPZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  ext i
  rw [show GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z by
    unfold GKEK.gradP GKEK.spacetimeMomentumPartial
    change (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i = _
    calc
      _ = inner ℝ
          (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left]
  exact averagingHolderPartialZeroOutside φ z i hz

private theorem averagingHolderGradQZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  ext i
  unfold GKEK.gradQ
  change (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i = 0
  let slice : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hpair : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (q, z.2.p)) :=
    contDiff_id.prodMk contDiff_const
  have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.q ∉ tsupport slice := by
    intro hq
    have hpull : z.2.q ∈
        (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hq
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  rw [show (gradient slice z.2.q) i =
      inner ℝ (gradient slice z.2.q) (EuclideanSpace.single i 1) by
        rw [EuclideanSpace.inner_single_right]
        simp]
  rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem averagingHolderDTZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.dT φ z = 0 := by
  let slice : ℝ → ℝ := fun t => φ (t, z.2)
  have hmap : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport slice := by
    intro ht
    have hpull : z.1 ∈ (fun t : ℝ => (t, z.2)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap ht
    exact hz (by simpa using hpull)
  change deriv slice z.1 = 0
  rw [deriv_of_notMem_tsupport hslice]

private theorem averagingHolderTransportZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.kineticTransport φ z = 0 := by
  rw [GKEK.kineticTransport, averagingHolderDTZeroOutside φ z hz,
    averagingHolderGradQZeroOutside φ z hz]
  simp

private theorem averagingHolderTestZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))

private theorem averagingHolderSetIntegralRestrict
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V : Set α}
    (hU : MeasurableSet U) (hVU : V ⊆ U) (g : α → ℝ)
    (hg : ∀ x ∈ U \ V, g x = 0) :
    ∫ x in U, g x ∂μ = ∫ x in V, g x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU hg

private theorem averagingHolderWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  rcases hG with ⟨_, hGmeas, hfLoc, hGLoc, htest⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hfLoc K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have heq := htest φ hφ hφU i
    have hleft := averagingHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) (by
        intro z hz
        have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
        rw [averagingHolderPartialZeroOutside φ z i hzφ, mul_zero])
    have hright := averagingHolderSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => G z i * φ z) (by
        intro z hz
        rw [averagingHolderTestZeroOutside φ z
          (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      ∫ z in V, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in U, G z i * φ z ∂volume := heq
      _ = -∫ z in V, G z i * φ z ∂volume := by rw [hright]

private theorem averagingHolderWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  rcases hsub with ⟨hG, hineq⟩
  refine ⟨averagingHolderWeakGradientRestrict hU hV hVU f G hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have hineqU := hineq φ hφ hφU hφnonneg
  have htransport := averagingHolderSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      rw [averagingHolderTransportZeroOutside φ z hzφ, mul_zero])
  have hdiffusion := averagingHolderSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      rw [averagingHolderGradPZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), inner_zero_right])
  have hsource := averagingHolderSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
      intro z hz
      rw [averagingHolderTestZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), mul_zero])
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
    _ ≤ -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := hineqU
    _ = -∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
          rw [hdiffusion, hsource]

private theorem averagingHolderMapRestrict {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) :
    Measure.map (averagingHolderChartMap h hh a)
        (volume.restrict (averagingHolderChartMap h hh a ⁻¹' E)) =
      ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
  have hΦ : Measurable (averagingHolderChartMap h hh a) := by
    fun_prop [averagingHolderChartMap, GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  apply Measure.ext
  intro F hF
  have hsets : averagingHolderChartMap h hh a ⁻¹' F ∩
      averagingHolderChartMap h hh a ⁻¹' E =
        averagingHolderChartMap h hh a ⁻¹' (E ∩ F) := by
    ext z
    simp [and_comm]
  calc
    Measure.map (averagingHolderChartMap h hh a)
        (volume.restrict (averagingHolderChartMap h hh a ⁻¹' E)) F =
        volume (averagingHolderChartMap h hh a ⁻¹' F ∩
          averagingHolderChartMap h hh a ⁻¹' E) := by
            rw [Measure.map_apply hΦ hF, Measure.restrict_apply (hΦ hF)]
    _ = ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) * volume (E ∩ F) := by
      rw [hsets]
      change volume ((fun z => GKEK.kolmogorovMul a
        (GKEK.kineticDilation h hh z)) ⁻¹' (E ∩ F)) = _
      exact pullbackPreimageVolume h hh a (E ∩ F) (hE.inter hF)
    _ = (ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) • volume.restrict E) F := by
      rw [smul_apply, Measure.restrict_apply hF, smul_eq_mul, Set.inter_comm E F]

private theorem averagingHolderPullbackL2Norm {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (h : ℝ) (hh : 0 < h) (a : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (F : ℝ × GKEK.Phase d → β)
    (hF : MemLp F 2 (volume.restrict E)) :
    MemLp (fun z => F (averagingHolderChartMap h hh a z)) 2
        (volume.restrict (averagingHolderChartMap h hh a ⁻¹' E)) ∧
      (eLpNorm (fun z => F (averagingHolderChartMap h hh a z)) 2
          (volume.restrict (averagingHolderChartMap h hh a ⁻¹' E))).toReal =
        h ^ (-(2 * (d : ℝ) + 1)) *
          (eLpNorm F 2 (volume.restrict E)).toReal := by
  let Φ := averagingHolderChartMap h hh a
  have hΦ : Measurable Φ := by
    change Measurable (fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z))
    fun_prop [averagingHolderChartMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap := averagingHolderMapRestrict h hh a E hE
  have hFmap : AEStronglyMeasurable F
      (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hF.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hnorm := eLpNorm_map_measure (p := (2 : ℝ≥0∞)) hFmap hΦ.aemeasurable
  have hnorm' : eLpNorm (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) =
      (ENNReal.ofReal (h⁻¹ ^ (4 * d + 2))) ^
          (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (volume.restrict E) := by
    calc
      eLpNorm (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) =
          eLpNorm F 2 (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := hnorm.symm
      _ = _ := by
        rw [hmap, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
        simp only [smul_eq_mul]
  have hfac : (ENNReal.ofReal (h⁻¹ ^ (4 * d + 2))) ^
      (1 / (2 : ℝ≥0∞)).toReal < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top
  have hmem : MemLp (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) := by
    rw [memLp_iff, hnorm']
    exact ENNReal.mul_lt_top hfac hF.eLpNorm_lt_top
  have hfactor :
      ((ENNReal.ofReal (h⁻¹ ^ (4 * d + 2))) ^
        (1 / (2 : ℝ≥0∞)).toReal).toReal =
          h ^ (-(2 * (d : ℝ) + 1)) := by
    rw [← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ h⁻¹ ^ (4 * d + 2))]
    have hexp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hexp, ← Real.rpow_natCast]
    have hinv : h⁻¹ = h ^ (-1 : ℝ) := by
      rw [Real.rpow_neg (le_of_lt hh), Real.rpow_one]
    rw [← Real.rpow_mul (le_of_lt (inv_pos.mpr hh)), hinv,
      ← Real.rpow_mul (le_of_lt hh)]
    congr 1
    push_cast
    ring
  refine ⟨by simpa [Function.comp_def, Φ] using hmem, ?_⟩
  have hnorm'' : eLpNorm (fun z => F (Φ z)) 2
      (volume.restrict (Φ ⁻¹' E)) =
        (ENNReal.ofReal (h⁻¹ ^ (4 * d + 2))) ^
          (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (volume.restrict E) := by
    simpa only [Function.comp_def] using hnorm'
  change (eLpNorm (fun z => F (Φ z)) 2
    (volume.restrict (Φ ⁻¹' E))).toReal = _
  rw [hnorm'', ENNReal.toReal_mul, hfactor]

private theorem averagingHolderPullbackTopNorm {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (S : ℝ × GKEK.Phase d → ℝ)
    (hS : MemLp S ⊤ volume) :
    MemLp (fun z => h ^ 2 * S (averagingHolderChartMap h hh a z)) ⊤
        (volume.restrict (averagingHolderChartMap h hh a ⁻¹' E)) ∧
      (eLpNorm (fun z => h ^ 2 * S (averagingHolderChartMap h hh a z)) ⊤
          (volume.restrict (averagingHolderChartMap h hh a ⁻¹' E))).toReal =
        h ^ 2 * (eLpNorm S ⊤ (volume.restrict E)).toReal := by
  let Φ := averagingHolderChartMap h hh a
  have hΦ : Measurable Φ := by
    change Measurable (fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z))
    fun_prop [averagingHolderChartMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hSOn : MemLp S ⊤ (volume.restrict E) :=
    hS.mono_measure Measure.restrict_le_self
  have hmap := averagingHolderMapRestrict h hh a E hE
  have hSmap : AEStronglyMeasurable S
      (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hSOn.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hnormMap := eLpNorm_map_measure (p := (⊤ : ℝ≥0∞)) hSmap hΦ.aemeasurable
  have hc : ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hSsmul := hSmap
  rw [hmap] at hSsmul
  have hnormScale : eLpNorm S ⊤
      (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) =
        eLpNorm S ⊤ (volume.restrict E) := by
    rw [hmap, eLpNorm_exponent_top hSsmul,
      eLpNorm_exponent_top hSOn.aestronglyMeasurable]
    exact eLpNormEssSup_ennreal_smul_measure hc S
  have hnorm : eLpNorm (S ∘ Φ) ⊤ (volume.restrict (Φ ⁻¹' E)) =
      eLpNorm S ⊤ (volume.restrict E) := hnormMap.symm.trans hnormScale
  have hmem : MemLp (S ∘ Φ) ⊤ (volume.restrict (Φ ⁻¹' E)) := by
    rw [memLp_iff, hnorm]
    exact hSOn.eLpNorm_lt_top
  have hscaled := hmem.const_mul (h ^ 2)
  refine ⟨by simpa [Function.comp_def, Φ] using hscaled, ?_⟩
  change (eLpNorm ((h ^ 2) • (S ∘ Φ)) ⊤
      (volume.restrict (Φ ⁻¹' E))).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal (sq_nonneg h), ENNReal.toReal_ofReal (sq_nonneg h), hnorm]

private noncomputable def averagingHolderEuclideanDistance {d : ℕ}
    (z z' : ℝ × GKEK.Phase d) : ℝ :=
  Real.sqrt (|z.1 - z'.1| ^ 2 + ‖z.2.q - z'.2.q‖ ^ 2 +
    ‖z.2.p - z'.2.p‖ ^ 2)

private theorem averagingHolderMetricComponents {d : ℕ}
    (z z' : ℝ × GKEK.Phase d) :
    |z.1 - z'.1| ≤ dist z z' ∧
      ‖z.2.q - z'.2.q‖ ≤ dist z z' ∧
      ‖z.2.p - z'.2.p‖ ≤ dist z z' := by
  have ht := norm_fst_le (z - z')
  have hp := norm_snd_le (z - z')
  refine ⟨?_, ?_, ?_⟩
  · simpa [dist_eq_norm, Real.norm_eq_abs] using ht
  · calc
      ‖z.2.q - z'.2.q‖ = ‖(z - z').2.q‖ := by congr 1
      _ ≤ ‖(z - z').2‖ := by
        simpa [GKEK.Phase.q] using
          WithLp.norm_fst_le (GKEK.Pos d) ((z - z').2)
      _ ≤ ‖z - z'‖ := hp
      _ = dist z z' := by rw [dist_eq_norm]
  · calc
      ‖z.2.p - z'.2.p‖ = ‖(z - z').2.p‖ := by congr 1
      _ ≤ ‖(z - z').2‖ := by
        simpa [GKEK.Phase.p] using
          WithLp.norm_snd_le (GKEK.Pos d) ((z - z').2)
      _ ≤ ‖z - z'‖ := hp
      _ = dist z z' := by rw [dist_eq_norm]

private theorem averagingHolderInverseDistanceBound {d : ℕ} (h : ℝ) (hh : 0 < h)
    (hhOne : h ≤ 1) (a z z' : ℝ × GKEK.Phase d) :
    averagingHolderEuclideanDistance
        (averagingHolderChartUnmap h hh a z) (averagingHolderChartUnmap h hh a z') ≤
      2 * (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by
  have hInv : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hhOne
  have hscale : 0 < (h⁻¹) ^ 3 := by positivity
  have hpow2 : (h⁻¹) ^ 2 ≤ (h⁻¹) ^ 3 := by nlinarith
  have hpow1 : h⁻¹ ≤ (h⁻¹) ^ 3 := by nlinarith
  have htcoord (x : ℝ × GKEK.Phase d) :
      (averagingHolderChartUnmap h hh a x).1 =
        (h⁻¹) ^ 2 * (x.1 - a.1) := by
    simp only [averagingHolderChartUnmap, GKEK.kineticDilation,
      GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    ring_nf
  have hqcoord (x : ℝ × GKEK.Phase d) :
      (averagingHolderChartUnmap h hh a x).2.q =
        (h⁻¹) ^ 3 • (x.2.q - a.2.q - (x.1 - a.1) • a.2.p) := by
    simp [averagingHolderChartUnmap, GKEK.kineticDilation,
      GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    module
  have hpcoord (x : ℝ × GKEK.Phase d) :
      (averagingHolderChartUnmap h hh a x).2.p = h⁻¹ • (x.2.p - a.2.p) := by
    simp [averagingHolderChartUnmap, GKEK.kineticDilation,
      GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    module
  have hD := averagingHolderMetricComponents z z'
  let L : ℝ := (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z'
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have htL : |(averagingHolderChartUnmap h hh a z).1 -
      (averagingHolderChartUnmap h hh a z').1| ≤ L := by
    rw [htcoord, htcoord]
    have htime : |z.1 - z'.1| ≤ dist z z' := hD.1
    have habs : |(z.1 - a.1) - (z'.1 - a.1)| = |z.1 - z'.1| := by
      congr 1
      ring
    calc
      |(h⁻¹) ^ 2 * (z.1 - a.1) - (h⁻¹) ^ 2 * (z'.1 - a.1)| =
          (h⁻¹) ^ 2 * |z.1 - z'.1| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity), habs]
      _ ≤ (h⁻¹) ^ 3 * dist z z' :=
        mul_le_mul hpow2 htime (abs_nonneg _) hscale.le
      _ ≤ L := by
        have hcoeff : (h⁻¹) ^ 3 ≤ (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) := by
          nlinarith [mul_nonneg hscale.le (norm_nonneg a.2.p)]
        dsimp [L]
        calc
          (h⁻¹) ^ 3 * dist z z' ≤
              ((h⁻¹) ^ 3 * (1 + ‖a.2.p‖)) * dist z z' :=
            mul_le_mul_of_nonneg_right hcoeff dist_nonneg
          _ = (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by ring
  have hqL : ‖(averagingHolderChartUnmap h hh a z).2.q -
      (averagingHolderChartUnmap h hh a z').2.q‖ ≤ L := by
    rw [hqcoord, hqcoord, ← smul_sub]
    have hqdiff :
        (z.2.q - a.2.q - (z.1 - a.1) • a.2.p) -
          (z'.2.q - a.2.q - (z'.1 - a.1) • a.2.p) =
            (z.2.q - z'.2.q) - (z.1 - z'.1) • a.2.p := by module
    rw [hqdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
    have hsum : ‖z.2.q - z'.2.q - (z.1 - z'.1) • a.2.p‖ ≤
        dist z z' * (1 + ‖a.2.p‖) := by
      calc
        _ ≤ ‖z.2.q - z'.2.q‖ + ‖(z.1 - z'.1) • a.2.p‖ := norm_sub_le _ _
        _ = ‖z.2.q - z'.2.q‖ + |z.1 - z'.1| * ‖a.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ dist z z' + dist z z' * ‖a.2.p‖ :=
          add_le_add hD.2.1 (mul_le_mul_of_nonneg_right hD.1 (norm_nonneg _))
        _ = _ := by ring
    calc
      (h⁻¹) ^ 3 * ‖z.2.q - z'.2.q - (z.1 - z'.1) • a.2.p‖ ≤
          (h⁻¹) ^ 3 * (dist z z' * (1 + ‖a.2.p‖)) :=
            mul_le_mul_of_nonneg_left hsum hscale.le
      _ = L := by dsimp [L]; ring
  have hpL : ‖(averagingHolderChartUnmap h hh a z).2.p -
      (averagingHolderChartUnmap h hh a z').2.p‖ ≤ L := by
    have hpdiff : (z.2.p - a.2.p) - (z'.2.p - a.2.p) = z.2.p - z'.2.p := by module
    rw [hpcoord, hpcoord, ← smul_sub, hpdiff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    dsimp [L]
    calc
      h⁻¹ * ‖z.2.p - z'.2.p‖ ≤ (h⁻¹) ^ 3 * dist z z' :=
        mul_le_mul hpow1 hD.2.2 (norm_nonneg _) hscale.le
      _ ≤ (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by
        have hcoeff : (h⁻¹) ^ 3 ≤ (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) := by
          nlinarith [mul_nonneg hscale.le (norm_nonneg a.2.p)]
        calc
          (h⁻¹) ^ 3 * dist z z' ≤
              ((h⁻¹) ^ 3 * (1 + ‖a.2.p‖)) * dist z z' :=
            mul_le_mul_of_nonneg_right hcoeff dist_nonneg
          _ = (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by ring
  have htSq : ((averagingHolderChartUnmap h hh a z).1 -
      (averagingHolderChartUnmap h hh a z').1) ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs]
    let t := (averagingHolderChartUnmap h hh a z).1 -
      (averagingHolderChartUnmap h hh a z').1
    have hmul := mul_nonneg (sub_nonneg.mpr htL) (add_nonneg hL (abs_nonneg t))
    nlinarith [hmul]
  have hqSq : ‖(averagingHolderChartUnmap h hh a z).2.q -
      (averagingHolderChartUnmap h hh a z').2.q‖ ^ 2 ≤ L ^ 2 := by
    let q := (averagingHolderChartUnmap h hh a z).2.q -
      (averagingHolderChartUnmap h hh a z').2.q
    have hmul := mul_nonneg (sub_nonneg.mpr hqL) (add_nonneg hL (norm_nonneg q))
    nlinarith [hmul]
  have hpSq : ‖(averagingHolderChartUnmap h hh a z).2.p -
      (averagingHolderChartUnmap h hh a z').2.p‖ ^ 2 ≤ L ^ 2 := by
    let p := (averagingHolderChartUnmap h hh a z).2.p -
      (averagingHolderChartUnmap h hh a z').2.p
    have hmul := mul_nonneg (sub_nonneg.mpr hpL) (add_nonneg hL (norm_nonneg p))
    nlinarith [hmul]
  unfold averagingHolderEuclideanDistance
  have hroot : Real.sqrt
      (|((averagingHolderChartUnmap h hh a z).1 -
          (averagingHolderChartUnmap h hh a z').1)| ^ 2 +
        ‖(averagingHolderChartUnmap h hh a z).2.q -
          (averagingHolderChartUnmap h hh a z').2.q‖ ^ 2 +
        ‖(averagingHolderChartUnmap h hh a z).2.p -
          (averagingHolderChartUnmap h hh a z').2.p‖ ^ 2) ≤ 2 * L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [sq_abs]
    nlinarith [htSq, hqSq, hpSq, sq_nonneg L]
  calc
    _ ≤ 2 * L := hroot
    _ = 2 * (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' := by dsimp [L]; ring

private theorem averagingHolderOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have htime : Continuous (fun z : ℝ × GKEK.Phase d => z.1 - z₀.1) :=
    continuous_fst.sub continuous_const
  have hqbase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q - z₀.2.q) :=
    hq.sub continuous_const
  have hqshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    hqbase.sub (htime.smul continuous_const)
  have hpmom : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqshear) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpmom) continuous_const)))

private theorem averagingHolderCylinderMeasurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem averagingHolderCoefficientNeg {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => -S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoefAE, hSbound⟩
  refine ⟨hlam, hlamΛ, hA, hB, hS.neg, hcoefAE, ?_⟩
  change MemLp (-S) ⊤ (volume.restrict Set.univ)
  exact hSbound.neg


private abbrev AveragingHolderUnitEstimate {d : ℕ} (lam Λ h α Cb : ℝ) : Prop :=
  ∀ (A' : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B' : ℝ × GKEK.Phase d → GKEK.Pos d) (S' f' : ℝ × GKEK.Phase d → ℝ),
    GKEK.Internal.Regularity.CoefficientClass lam (max Λ (h * Λ)) A' B' S' →
    GKEK.IsWeakSolution
      (GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) A' B' S' f' →
    GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f' →
    ∃ F : ℝ × GKEK.Phase d → ℝ,
      ContinuousOn F (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), F z = f' z) ∧
      (∀ z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0),
        |F z| ≤ Cb * (ENNReal.toReal (eLpNorm f' 2 (volume.restrict
          (GKEK.kineticCylinder (d := d) 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)))) +
          ENNReal.toReal (eLpNorm S' ⊤ (volume.restrict
            (GKEK.kineticCylinder (d := d) 2 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))))) ∧
      ∀ z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        ∀ z' ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0), z ≠ z' →
          |F z - F z'| ≤ Cb * averagingHolderEuclideanDistance z z' ^ α *
            (ENNReal.toReal (eLpNorm f' 2 (volume.restrict
              (GKEK.kineticCylinder (d := d) 2 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))) +
              ENNReal.toReal (eLpNorm S' ⊤ (volume.restrict
                (GKEK.kineticCylinder (d := d) 2 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)))))

private theorem averagingHolderChartRepresentative {d : ℕ} (_hd : 0 < d)
    (lam Λ h : ℝ) (hh : 0 < h) (hhOne : h ≤ 1)
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (z₀ a : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hchart : GKEK.kineticCylinder (2 * h) (by positivity) a ⊆
      GKEK.kineticCylinder R hR z₀)
    (haQr : a ∈ GKEK.kineticCylinder r hr z₀)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hweak : GKEK.IsWeakSolution (GKEK.kineticOpenCylinder R hR z₀) A B S f)
    (hH : GKEK.IsKineticCylinderH R hR z₀ f)
    (α Cb : ℝ) (hαpos : 0 < α) (_hαlt : α < 1) (hCb : 0 < Cb)
    (hApply : AveragingHolderUnitEstimate (d := d) lam Λ h α Cb) :
    let Q₀ := GKEK.kineticCylinder R hR z₀
    let N := (eLpNorm f 2 (volume.restrict Q₀)).toReal +
      (eLpNorm S ⊤ (volume.restrict Q₀)).toReal
    let P := 1 + ‖z₀.2.p‖
    let K := Cb * h ^ (-(2 * (d : ℝ) + 1)) *
      max 1 ((2 * (h⁻¹) ^ 3 * (1 + r)) ^ α)
    ∃ g : ℝ × GKEK.Phase d → ℝ,
      ContinuousOn g (GKEK.kineticCylinder h hh a) ∧
      g =ᵐ[volume.restrict (GKEK.kineticCylinder h hh a)] f ∧
      (∀ z ∈ GKEK.kineticCylinder h hh a, |g z| ≤ K * N) ∧
      ∀ z ∈ GKEK.kineticCylinder h hh a, ∀ z' ∈ GKEK.kineticCylinder h hh a,
        |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α := by
  classical
  let Q₀ : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R hR z₀
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let U₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z)
  have hΦeq : Φ = averagingHolderChartMap h hh a := by
    funext z
    rfl
  let Ψ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := averagingHolderChartUnmap h hh a
  let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => h • B (Φ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => h ^ 2 * S (Φ z)
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  let fac : ℝ := h ^ (-(2 * (d : ℝ) + 1))
  let D : ℝ := 2 * (h⁻¹) ^ 3 * (1 + r)
  let K : ℝ := Cb * fac * max 1 (D ^ α)
  let N : ℝ := (eLpNorm f 2 (volume.restrict Q₀)).toReal +
    (eLpNorm S ⊤ (volume.restrict Q₀)).toReal
  let P : ℝ := 1 + ‖z₀.2.p‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hfacpos : 0 < fac := by dsimp [fac]; exact Real.rpow_pos_of_pos hh _
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hΦcont : Continuous Φ := by
    change Continuous (fun z => GKEK.kolmogorovMul a (GKEK.kineticDilation h hh z))
    fun_prop [averagingHolderChartMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hΨcont : Continuous Ψ := by
    change Continuous (fun z => GKEK.kineticDilation h⁻¹ (by positivity)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))
    fun_prop [averagingHolderChartUnmap, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hImage : GKEK.kineticCylinder h hh a = Φ '' Q₁ := by
    have h := (GKEK.Internal.Regularity.cylinders (d := d) h hh a).2.2.1
    simpa [Φ, Q₁, averagingHolderChartMap, GKEK.kolmogorovLeftTranslate,
      Set.image_image] using h
  have hΨQ : ∀ z ∈ GKEK.kineticCylinder h hh a, Ψ z ∈ Q₁ := by
    intro z hz
    rw [hImage] at hz
    rcases hz with ⟨x, hx, hxz⟩
    have hzx : Ψ z = x := by
      rw [← hxz]
      exact (averagingHolderChartInverse h hh a x).2
    rw [hzx]
    exact hx
  have hQouterMeas : MeasurableSet Q₀ :=
    averagingHolderCylinderMeasurableSet R hR z₀
  have hQ₂pre : Q₂ ⊆ Φ ⁻¹' Q₀ := by
    intro z hz
    apply hchart
    rw [averagingHolderChartImage h hh a]
    exact ⟨z, hz, rfl⟩
  have hFpull := averagingHolderPullbackL2Norm h hh a Q₀ hQouterMeas f
    (by rcases hH with ⟨_, hf, _, _⟩; exact hf)
  have hF₂ : MemLp fρ 2 (volume.restrict Q₂) := by
    have hpre : MemLp (fun z => f (Φ z)) 2
        (volume.restrict (Φ ⁻¹' Q₀)) := by
      simpa only [hΦeq] using hFpull.1
    have hres := hpre.mono_measure (Measure.restrict_mono hQ₂pre le_rfl)
    simpa [fρ] using hres
  have hcoefForS := hcoef
  rcases hcoefForS with ⟨_, _, _, _, _, _, hSbound⟩
  have hSglobal : MemLp S ⊤ volume := by
    change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
    simpa only [Measure.restrict_univ] using hSbound
  have hSpull := averagingHolderPullbackTopNorm h hh a Q₀ hQouterMeas S hSglobal
  have hS₂ : MemLp Sρ ⊤ (volume.restrict Q₂) := by
    have hpre : MemLp (fun z => h ^ 2 * S (Φ z)) ⊤
        (volume.restrict (Φ ⁻¹' Q₀)) := by
      simpa only [hΦeq] using hSpull.1
    have hres := hpre.mono_measure (Measure.restrict_mono hQ₂pre le_rfl)
    simpa [Sρ] using hres
  have hF₂norm : (eLpNorm fρ 2 (volume.restrict Q₂)).toReal ≤ fac *
      (eLpNorm f 2 (volume.restrict Q₀)).toReal := by
    have hpreNorm := hFpull.2
    have hpreMem : MemLp (fun z => f (Φ z)) 2
        (volume.restrict (Φ ⁻¹' Q₀)) := by
      simpa only [hΦeq] using hFpull.1
    have hmono : eLpNorm (fun z => f (Φ z)) 2 (volume.restrict Q₂) ≤
        eLpNorm (fun z => f (Φ z)) 2 (volume.restrict (Φ ⁻¹' Q₀)) :=
      eLpNorm_mono_measure (fun z => f (Φ z))
        (Measure.restrict_mono hQ₂pre le_rfl)
    have hreal := ENNReal.toReal_mono hpreMem.eLpNorm_lt_top.ne hmono
    simpa [fρ, fac] using hreal.trans_eq hpreNorm
  have hS₂norm : (eLpNorm Sρ ⊤ (volume.restrict Q₂)).toReal ≤ h ^ 2 *
      (eLpNorm S ⊤ (volume.restrict Q₀)).toReal := by
    have hpreMem : MemLp (fun z => h ^ 2 * S (Φ z)) ⊤
        (volume.restrict (Φ ⁻¹' Q₀)) := by
      simpa only [hΦeq] using hSpull.1
    have hmono : eLpNorm (fun z => h ^ 2 * S (Φ z)) ⊤ (volume.restrict Q₂) ≤
        eLpNorm (fun z => h ^ 2 * S (Φ z)) ⊤
          (volume.restrict (Φ ⁻¹' Q₀)) :=
      eLpNorm_mono_measure (fun z => h ^ 2 * S (Φ z))
        (Measure.restrict_mono hQ₂pre le_rfl)
    have hreal := ENNReal.toReal_mono hpreMem.eLpNorm_lt_top.ne hmono
    simpa [Sρ] using hreal.trans_eq (by simpa only [hΦeq] using hSpull.2)
  have hfac : 1 ≤ fac := by
    dsimp [fac]
    have hexp : -(2 * (d : ℝ) + 1) ≤ 0 := by
      have hdcast : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hhOne hexp
  have hhSq : h ^ 2 ≤ 1 := by nlinarith
  have hnorm : (eLpNorm fρ 2 (volume.restrict Q₂)).toReal +
      (eLpNorm Sρ ⊤ (volume.restrict Q₂)).toReal ≤ fac * N := by
    calc
      _ ≤ fac * (eLpNorm f 2 (volume.restrict Q₀)).toReal +
          h ^ 2 * (eLpNorm S ⊤ (volume.restrict Q₀)).toReal :=
        add_le_add hF₂norm hS₂norm
      _ ≤ fac * (eLpNorm f 2 (volume.restrict Q₀)).toReal +
          fac * (eLpNorm S ⊤ (volume.restrict Q₀)).toReal := by
        gcongr
        exact le_trans hhSq hfac
      _ = fac * N := by dsimp [N]; ring
  have hcoefρ : GKEK.Internal.Regularity.CoefficientClass lam (max Λ (h * Λ))
      Aρ Bρ Sρ := by
    simpa [Aρ, Bρ, Sρ, Φ, averagingHolderChartMap] using
      GKEK.Internal.Regularity.pullbackCoefficientClass lam Λ h hh a A B S hcoef
  have hsourceOpen : IsOpen (GKEK.kineticOpenCylinder R hR z₀) :=
    averagingHolderOpenCylinderIsOpen R hR z₀
  have hU₂open : IsOpen U₂ := averagingHolderOpenCylinderIsOpen 2 (by norm_num) _
  have hUpreOpen : IsOpen (Φ ⁻¹' GKEK.kineticOpenCylinder R hR z₀) :=
    hsourceOpen.preimage hΦcont
  have hU₂sub : U₂ ⊆ Φ ⁻¹' GKEK.kineticOpenCylinder R hR z₀ := by
    intro z hz
    exact averagingHolderChartOpenSubset R h hR hh z₀ a hchart z hz
  rcases hH with ⟨G, hfL2, hGL2, hGweak⟩
  have hGradPull : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Φ ⁻¹' GKEK.kineticOpenCylinder R hR z₀) fρ
      (fun z => h • G (Φ z)) := by
    simpa [Φ, fρ] using pullbackWeakMomentumGradientOn h hh a
      (GKEK.kineticOpenCylinder R hR z₀) f G hGweak
  have hGradRestrict : GKEK.HasWeakMomentumGradientSpacetimeOn U₂ fρ
      (fun z => h • G (Φ z)) := by
    apply averagingHolderWeakGradientRestrict hUpreOpen hU₂open hU₂sub fρ
      (fun z => h • G (Φ z))
    exact hGradPull
  have hGpull := averagingHolderPullbackL2Norm h hh a Q₀ hQouterMeas G hGL2
  have hG₂ : MemLp (fun z => h • G (Φ z)) 2 (volume.restrict Q₂) := by
    have hpre : MemLp (fun z => G (Φ z)) 2
        (volume.restrict (Φ ⁻¹' Q₀)) := by
      simpa only [hΦeq] using hGpull.1
    have hres : MemLp (fun z => G (Φ z)) 2 (volume.restrict Q₂) :=
      hpre.mono_measure (Measure.restrict_mono hQ₂pre le_rfl)
    exact hres.const_smul h
  have hHρ : GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fρ := ⟨fun z => h • G (Φ z), hF₂, hG₂, hGradRestrict⟩
  have hHspace : f ∈ GKEK.HSpace (GKEK.kineticOpenCylinder R hR z₀) := by
    change GKEK.MomentumSobolevSpacetimeOn (GKEK.kineticOpenCylinder R hR z₀) f
    exact ⟨G, hGweak⟩
  have hcoefNeg := averagingHolderCoefficientNeg hcoef
  have hnegSub : GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder R hR z₀)
      A B (fun z => -S z) (fun z => -f z) :=
    ((GKEK.Internal.Regularity.weakClasses (GKEK.kineticOpenCylinder R hR z₀)
      hsourceOpen lam Λ A B S hcoef).2.1 f hHspace).mp hweak.2
  rcases hweak.1 with ⟨Gsub, hsub⟩
  have hsubPull : GKEK.WeakSubsolutionWithGradient
      (Φ ⁻¹' GKEK.kineticOpenCylinder R hR z₀) Aρ Bρ Sρ fρ
      (fun z => h • Gsub (Φ z)) := by
    simpa [Aρ, Bρ, Sρ, fρ, Φ] using pullbackWeakSubsolutionOn h hh a
      (GKEK.kineticOpenCylinder R hR z₀) lam Λ A B S f hcoef Gsub hsub
  have hsubρ : GKEK.IsWeakSubsolution U₂ Aρ Bρ Sρ fρ := by
    exact ⟨(fun z => h • Gsub (Φ z)),
      averagingHolderWeakSubsolutionRestrict hUpreOpen hU₂open hU₂sub
        Aρ Bρ Sρ fρ (fun z => h • Gsub (Φ z)) hsubPull⟩
  have hnegPull : GKEK.WeakSubsolutionWithGradient
      (Φ ⁻¹' GKEK.kineticOpenCylinder R hR z₀) Aρ Bρ
      (fun z => -Sρ z) (fun z => -fρ z)
      (fun z => h • Classical.choose hnegSub (Φ z)) := by
    simpa [Aρ, Bρ, Sρ, fρ, Φ, mul_neg, neg_mul] using
      pullbackWeakSubsolutionOn h hh a
        (GKEK.kineticOpenCylinder R hR z₀) lam Λ A B
        (fun z => -S z) (fun z => -f z) hcoefNeg
        (Classical.choose hnegSub) (Classical.choose_spec hnegSub)
  have hnegSubρ : GKEK.IsWeakSubsolution U₂ Aρ Bρ
      (fun z => -Sρ z) (fun z => -fρ z) := by
    exact ⟨(fun z => h • Classical.choose hnegSub (Φ z)),
      averagingHolderWeakSubsolutionRestrict hUpreOpen hU₂open hU₂sub
      Aρ Bρ (fun z => -Sρ z) (fun z => -fρ z)
      (fun z => h • Classical.choose hnegSub (Φ z)) hnegPull⟩
  have hHspaceρ : fρ ∈ GKEK.HSpace U₂ := by
    change GKEK.MomentumSobolevSpacetimeOn U₂ fρ
    exact ⟨fun z => h • G (Φ z), hGradRestrict⟩
  have hweakClassρ := GKEK.Internal.Regularity.weakClasses U₂ hU₂open
    lam (max Λ (h * Λ)) Aρ Bρ Sρ hcoefρ
  have hsuperρ : GKEK.IsWeakSupersolution U₂ Aρ Bρ Sρ fρ := by
    apply (hweakClassρ.2.1 fρ hHspaceρ).mpr
    simpa [Sρ, fρ, mul_neg, neg_mul] using hnegSubρ
  have hweakρ : GKEK.IsWeakSolution U₂ Aρ Bρ Sρ fρ := ⟨hsubρ, hsuperρ⟩
  have hF := hApply Aρ Bρ Sρ fρ hcoefρ hweakρ hHρ
  rcases hF with ⟨F, hFcont, hFae, hFbound⟩
  have hΨcontOn : ContinuousOn Ψ (GKEK.kineticCylinder h hh a) :=
    hΨcont.continuousOn
  have hΦsurj : Function.Surjective Φ := fun z => ⟨Ψ z,
    (averagingHolderChartInverse h hh a z).1⟩
  have hRange : MeasurableSet (Set.range Φ) := by
    rw [Set.range_eq_univ.mpr hΦsurj]
    exact MeasurableSet.univ
  have hΦemb : MeasurableEmbedding Φ :=
    MeasurableEmbedding.of_measurable_inverse (f := Φ) hΦcont.measurable hRange
      hΨcont.measurable (fun z => (averagingHolderChartInverse h hh a z).2)
  let g : ℝ × GKEK.Phase d → ℝ := fun z => F (Ψ z)
  have hgcont : ContinuousOn g (GKEK.kineticCylinder h hh a) := by
    change ContinuousOn (fun z => F (Ψ z)) (GKEK.kineticCylinder h hh a)
    exact hFcont.comp hΨcontOn hΨQ
  have hFaeComp : ∀ᵐ z ∂volume.restrict Q₁,
      (fun x => F (Ψ x) = f x) (Φ z) := by
    filter_upwards [hFae] with z hz
    calc
      F (Ψ (Φ z)) = F z := congrArg F (averagingHolderChartInverse h hh a z).2
      _ = f (Φ z) := hz
  have hFaeMap : ∀ᵐ z ∂(volume.restrict Q₁).map Φ,
      F (Ψ z) = f z := hΦemb.ae_map_iff.2 hFaeComp
  have hQhMeas : MeasurableSet (GKEK.kineticCylinder h hh a) :=
    averagingHolderCylinderMeasurableSet h hh a
  have hMap : Measure.map Φ (volume.restrict Q₁) =
      ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) •
        volume.restrict (GKEK.kineticCylinder h hh a) := by
    have hpre : Φ ⁻¹' GKEK.kineticCylinder h hh a = Q₁ := by
      simpa [Φ, averagingHolderChartMap] using pullbackCylinderPreimage h hh a
    have hpreMap : averagingHolderChartMap h hh a ⁻¹'
        GKEK.kineticCylinder h hh a = Q₁ := by
      rw [← hΦeq]
      exact hpre
    have htemp := averagingHolderMapRestrict h hh a
      (GKEK.kineticCylinder h hh a) hQhMeas
    rw [hpreMap] at htemp
    simpa only [hΦeq] using htemp
  have hscale : ENNReal.ofReal (h⁻¹ ^ (4 * d + 2)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hFaePhysical : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder h hh a),
      g z = f z := by
    simpa only [hMap, Measure.ae_ennreal_smul_measure_eq hscale, g, Ψ] using hFaeMap
  have hKcoef : Cb * fac * D ^ α ≤ K := by
    dsimp [K]
    exact mul_le_mul_of_nonneg_left (le_max_right 1 (D ^ α))
      (mul_nonneg hCb.le hfacpos.le)
  have hCbFac : Cb * fac ≤ K := by
    dsimp [K]
    calc
      Cb * fac = Cb * fac * 1 := by ring
      _ ≤ Cb * fac * max 1 (D ^ α) :=
        mul_le_mul_of_nonneg_left (le_max_left 1 (D ^ α))
          (mul_nonneg hCb.le hfacpos.le)
  have hChartSup : ∀ z ∈ GKEK.kineticCylinder h hh a, |g z| ≤ K * N := by
    intro z hz
    have hbound := hFbound.1 (Ψ z) (hΨQ z hz)
    calc
      |g z| ≤ Cb * ((eLpNorm fρ 2 (volume.restrict Q₂)).toReal +
          (eLpNorm Sρ ⊤ (volume.restrict Q₂)).toReal) := by simpa [g, Ψ] using hbound
      _ ≤ Cb * (fac * N) := mul_le_mul_of_nonneg_left hnorm hCb.le
      _ = (Cb * fac) * N := by ring
      _ ≤ K * N := mul_le_mul_of_nonneg_right hCbFac hN
  have hαnonneg : 0 ≤ α := hαpos.le
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hChartHolder : ∀ z ∈ GKEK.kineticCylinder h hh a,
      ∀ z' ∈ GKEK.kineticCylinder h hh a,
        |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α := by
    intro z hz z' hz'
    by_cases hzz' : z ≠ z'
    · have hneq : Ψ z ≠ Ψ z' := by
        intro heq
        apply hzz'
        calc
          z = Φ (Ψ z) := (averagingHolderChartInverse h hh a z).1.symm
          _ = Φ (Ψ z') := congrArg Φ heq
          _ = z' := (averagingHolderChartInverse h hh a z').1
      have hFholder := hFbound.2 (Ψ z) (hΨQ z hz) (Ψ z')
        (hΨQ z' hz') hneq
      have haMom : ‖a.2.p - z₀.2.p‖ < r := by
        exact haQr.2.2.2
      have haNorm : ‖a.2.p‖ ≤ ‖a.2.p - z₀.2.p‖ + ‖z₀.2.p‖ := by
        calc
          ‖a.2.p‖ = ‖(a.2.p - z₀.2.p) + z₀.2.p‖ := by congr 1; abel
          _ ≤ ‖a.2.p - z₀.2.p‖ + ‖z₀.2.p‖ := norm_add_le _ _
      have haFactor : 1 + ‖a.2.p‖ ≤ (1 + r) * P := by
        dsimp [P]
        have hmul := mul_nonneg hr.le (norm_nonneg z₀.2.p)
        nlinarith
      have hEuclidean : averagingHolderEuclideanDistance (Ψ z) (Ψ z') ≤
          D * P * dist z z' := by
        calc
          _ ≤ 2 * (h⁻¹) ^ 3 * (1 + ‖a.2.p‖) * dist z z' :=
            averagingHolderInverseDistanceBound h hh hhOne a z z'
          _ ≤ 2 * (h⁻¹) ^ 3 * ((1 + r) * P) * dist z z' := by gcongr
          _ = D * P * dist z z' := by dsimp [D]; ring
      have hEuclideanPow : averagingHolderEuclideanDistance (Ψ z) (Ψ z') ^ α ≤
          D ^ α * P ^ α * dist z z' ^ α := by
        have hdist0 : 0 ≤ dist z z' := dist_nonneg
        have heuclidean0 : 0 ≤ averagingHolderEuclideanDistance (Ψ z) (Ψ z') := by
          unfold averagingHolderEuclideanDistance; positivity
        calc
          _ ≤ (D * P * dist z z') ^ α := Real.rpow_le_rpow heuclidean0 hEuclidean hαnonneg
          _ = D ^ α * P ^ α * dist z z' ^ α := by
            rw [show D * P * dist z z' = (D * P) * dist z z' by ring,
              Real.mul_rpow (mul_nonneg hDpos.le hPpos.le) hdist0,
              Real.mul_rpow hDpos.le hPpos.le]
      have heuclideanPowNonneg :
          0 ≤ averagingHolderEuclideanDistance (Ψ z) (Ψ z') ^ α := by
        unfold averagingHolderEuclideanDistance; positivity
      have hcoefBound : Cb * fac * D ^ α ≤ K := hKcoef
      have hrestNonneg : 0 ≤ P ^ α * N * dist z z' ^ α := by positivity
      calc
        |g z - g z'| ≤ Cb * averagingHolderEuclideanDistance (Ψ z) (Ψ z') ^ α *
            ((eLpNorm fρ 2 (volume.restrict Q₂)).toReal +
              (eLpNorm Sρ ⊤ (volume.restrict Q₂)).toReal) := by
          simpa [g, Ψ] using hFholder
        _ ≤ Cb * (D ^ α * P ^ α * dist z z' ^ α) * (fac * N) := by
          calc
            _ ≤ Cb * averagingHolderEuclideanDistance (Ψ z) (Ψ z') ^ α * (fac * N) :=
              mul_le_mul_of_nonneg_left hnorm
                (mul_nonneg hCb.le heuclideanPowNonneg)
            _ ≤ Cb * (D ^ α * P ^ α * dist z z' ^ α) * (fac * N) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hEuclideanPow hCb.le)
                (mul_nonneg hfacpos.le hN)
        _ = (Cb * fac * D ^ α) * (P ^ α * N * dist z z' ^ α) := by ring
        _ ≤ K * (P ^ α * N * dist z z' ^ α) :=
          mul_le_mul_of_nonneg_right hcoefBound hrestNonneg
        _ = K * P ^ α * N * dist z z' ^ α := by ring
    · have heq : z = z' := not_ne_iff.mp hzz'
      subst z'
      simp [Real.zero_rpow (ne_of_gt hαpos)]
  refine ⟨g, hgcont, hFaePhysical, hChartSup, hChartHolder⟩

/-- The strict-pair Hölder estimate used for averaging; the strict-pair Hölder application. -/
theorem averagingHolder {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) (r R : ℝ)
    (hr : 0 < r) (hR : r < R) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (z₀ : ℝ × GKEK.Phase d)
        (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsWeakSolution (GKEK.kineticOpenCylinder R (lt_trans hr hR) z₀)
          A B S f →
        GKEK.IsKineticCylinderH R (lt_trans hr hR) z₀ f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R (lt_trans hr hR) z₀), |S z| ≤ Λ) →
        ∃ g : ℝ × GKEK.Phase d → ℝ,
          ContinuousOn g (GKEK.kineticCylinder r hr z₀) ∧
          (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), g z = f z) ∧
          ∀ z ∈ GKEK.kineticCylinder r hr z₀,
            ∀ z' ∈ GKEK.kineticCylinder r hr z₀,
              |g z - g z'| ≤ C * (1 + ‖z₀.2.p‖) ^ α *
                ((eLpNorm f 2 (volume.restrict
                    (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal +
                  (eLpNorm S ⊤ (volume.restrict
                    (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal) *
                ‖z - z'‖ ^ α := by
  obtain ⟨h, hh, hhOne, hChart⟩ :=
    GKEK.Internal.Regularity.localHolderChartRadius r R hr hR
  obtain ⟨α, Cb, hα, hαlt, hCb, hBapply⟩ :=
    GKEK.Internal.Regularity.holderTheorem hd lam (max Λ (h * Λ))
  obtain ⟨L, hL, hNearby⟩ :=
    GKEK.Internal.Regularity.localHolderNearbyPairChart r h hr hh
  let K : ℝ := Cb * h ^ (-(2 * (d : ℝ) + 1)) *
    max 1 ((2 * (h⁻¹) ^ 3 * (1 + r)) ^ α)
  let C : ℝ := max K (2 * K * L ^ α)
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le hKpos (le_max_left _ _)
  have hApply : AveragingHolderUnitEstimate (d := d) lam Λ h α Cb := by
    intro A' B' S' f' hcoef' hweak' hH'
    obtain ⟨F, hFc, hFae, hFbounds⟩ :=
      hBapply A' B' S' f' hcoef' hweak' hH'
    refine ⟨F, hFc, hFae, ?_, ?_⟩
    · intro z hz
      exact (hFbounds z hz).1
    · intro z hz z' hz' hne
      simpa [averagingHolderEuclideanDistance] using
        (hFbounds z hz).2 z z' hz hz' hne
  refine ⟨α, C, hα, hCpos, ?_⟩
  intro z₀ A B S f hcoef hweak hH _hSbound
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let N : ℝ :=
    (eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal +
      (eLpNorm S ⊤ (volume.restrict
        (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal
  let P : ℝ := 1 + ‖z₀.2.p‖
  have hRep (a : Q) :
      ∃ g : ℝ × GKEK.Phase d → ℝ,
        ContinuousOn g (GKEK.kineticCylinder h hh a.1) ∧
        g =ᵐ[volume.restrict (GKEK.kineticCylinder h hh a.1)] f ∧
        (∀ z ∈ GKEK.kineticCylinder h hh a.1, |g z| ≤ K * N) ∧
        ∀ z ∈ GKEK.kineticCylinder h hh a.1,
          ∀ z' ∈ GKEK.kineticCylinder h hh a.1,
            |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α := by
    obtain ⟨g, hgcont, hgae, hsup, hholder⟩ :=
      GKEK.Internal.Regularity.averagingHolderChartRepresentative hd lam Λ h hh hhOne
        r R hr (lt_trans hr hR) z₀ a.1 f A B S (hChart z₀ a.1 a.2) a.2
        hcoef hweak hH α Cb hα hαlt hCb hApply
    refine ⟨g, hgcont, hgae, ?_, ?_⟩
    · simpa [K, N] using hsup
    · simpa [K, N, P] using hholder
  let gChart : Q → (ℝ × GKEK.Phase d → ℝ) := fun a => Classical.choose (hRep a)
  have hRepSpec (a : Q) := Classical.choose_spec (hRep a)
  obtain ⟨g, hgae, hGlue⟩ :=
    GKEK.Internal.Regularity.localHolderGlueCharts r h hr hh z₀ f gChart
      (fun a => (hRepSpec a).1) (fun a => (hRepSpec a).2.1)
  have hself (z : ℝ × GKEK.Phase d) :
      z ∈ GKEK.kineticCylinder h hh z := by
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq]
    exact ⟨by linarith [pow_pos hh 2], le_rfl,
      by simpa using pow_pos hh 3, by simpa using hh⟩
  have hsup : ∀ z ∈ Q, |g z| ≤ K * N := by
    intro z hz
    let a : Q := ⟨z, hz⟩
    have hEq := hGlue a (show z ∈ Q ∩ GKEK.kineticCylinder h hh a.1 from
      ⟨hz, hself z⟩)
    calc
      |g z| = |gChart a z| := congrArg abs hEq
      _ ≤ K * N := (hRepSpec a).2.2.1 z (hself z)
  have hnear : ∀ z ∈ Q, ∀ z' ∈ Q, L * P * dist z z' < 1 →
      |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α := by
    intro z hz z' hz' hclose
    obtain ⟨a, ha, hzA, hz'A⟩ :=
      hNearby (d := d) z₀ z hz z' hz' (by simpa [P] using hclose)
    let aQ : Q := ⟨a, ha⟩
    have hEq := hGlue aQ (show z ∈ Q ∩ GKEK.kineticCylinder h hh aQ.1 from
      ⟨hz, hzA⟩)
    have hEq' := hGlue aQ (show z' ∈ Q ∩ GKEK.kineticCylinder h hh aQ.1 from
      ⟨hz', hz'A⟩)
    calc
      |g z - g z'| = |gChart aQ z - gChart aQ z'| := by rw [hEq, hEq']
      _ ≤ K * P ^ α * N * dist z z' ^ α :=
        (hRepSpec aQ).2.2.2 z hzA z' hz'A
  have hK : 0 ≤ K := hKpos.le
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hP : 1 ≤ P := by
    dsimp [P]
    linarith [norm_nonneg z₀.2.p]
  have hGlobal := GKEK.Internal.Regularity.holderBoundsOfNearbyPairs Q g α K L P N
    hα hK hL.le hP hN hsup hnear
  obtain ⟨hgcont, _hgsup, hgholder⟩ := hGlobal
  refine ⟨g, hgcont, hgae, ?_⟩
  intro z hz z' hz'
  calc
    |g z - g z'| ≤ max K (2 * K * L ^ α) * P ^ α * N * dist z z' ^ α :=
      hgholder z hz z' hz'
    _ = C * (1 + ‖z₀.2.p‖) ^ α *
          ((eLpNorm f 2 (volume.restrict
              (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal +
            (eLpNorm S ⊤ (volume.restrict
              (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal) *
          ‖z - z'‖ ^ α := by
      simp [C, P, N, dist_eq_norm]

end GKEK.Internal.Regularity

end
