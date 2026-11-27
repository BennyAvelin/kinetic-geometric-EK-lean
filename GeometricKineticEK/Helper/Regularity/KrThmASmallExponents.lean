/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmAMoser
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalities

/-! # Small-exponent local upper bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Regularity

private theorem smallExponent_cylinder_mono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem smallExponent_openCylinder_mono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem smallExponent_partial_zero_outside {d : ℕ}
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
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem smallExponent_positionPartial_zero_outside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) :
    fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
      (EuclideanSpace.single i 1) = 0 := by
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
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.q (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem smallExponent_test_zero_outside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))

private theorem smallExponent_gradP_zero_outside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  ext i
  rw [show GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z by
    unfold GKEK.gradP GKEK.spacetimeMomentumPartial
    change (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i = _
    calc
      _ = inner ℝ (gradient
          (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left]
  exact smallExponent_partial_zero_outside φ z i hz

private theorem smallExponent_gradQ_zero_outside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  ext i
  unfold GKEK.gradQ
  change (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i = 0
  rw [show (gradient
      (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i =
        fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
          (EuclideanSpace.single i 1) by
      calc
        _ = inner ℝ (gradient
            (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q)
            (EuclideanSpace.single i 1) := by rw [EuclideanSpace.inner_single_right]; simp
        _ = _ := inner_gradient_left]
  exact smallExponent_positionPartial_zero_outside φ z i hz

private theorem smallExponent_dT_zero_outside {d : ℕ}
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

private theorem smallExponent_transport_zero_outside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.kineticTransport φ z = 0 := by
  rw [GKEK.kineticTransport, smallExponent_dT_zero_outside φ z hz,
    smallExponent_gradQ_zero_outside φ z hz]
  simp

private theorem smallExponent_setIntegral_eq_of_zero_off
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {D V : Set α}
    (hD : MeasurableSet D) (hVD : V ⊆ D) (g : α → ℝ)
    (hg : ∀ x ∈ D \ V, g x = 0) :
    ∫ x in D, g x ∂μ = ∫ x in V, g x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hVD hg

private theorem smallExponent_weakGradient_restrict {d : ℕ}
    {D V : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D) (hV : IsOpen V)
    (hVD : V ⊆ D) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  rcases hG with ⟨_, hGmeas, hfLoc, hGLoc, htest⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVD), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hfLoc K hK (hKV.trans hVD)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVD)
  · intro φ hφ hφV i
    have hφD : tsupport φ ⊆ D := hφV.trans hVD
    have hidentity := htest φ hφ hφD i
    have hleft := smallExponent_setIntegral_eq_of_zero_off (μ := volume)
      hD.measurableSet hVD
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) (by
        intro z hz
        have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
        rw [smallExponent_partial_zero_outside φ z i hzφ, mul_zero])
    have hright := smallExponent_setIntegral_eq_of_zero_off (μ := volume)
      hD.measurableSet hVD
      (fun z => G z i * φ z) (by
        intro z hz
        rw [smallExponent_test_zero_outside φ z
          (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      ∫ z in V, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in D, G z i * φ z ∂volume := hidentity
      _ = -∫ z in V, G z i * φ z ∂volume := by rw [hright]

private theorem smallExponent_weakSubsolution_restrict {d : ℕ}
    {D V : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D) (hV : IsOpen V)
    (hVD : V ⊆ D) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient D A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  rcases hsub with ⟨hG, hineq⟩
  refine ⟨smallExponent_weakGradient_restrict hD hV hVD f G hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have hφD : tsupport φ ⊆ D := hφV.trans hVD
  have hineqD := hineq φ hφ hφD hφnonneg
  have htransport := smallExponent_setIntegral_eq_of_zero_off
    (μ := volume) hD.measurableSet hVD
    (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      rw [smallExponent_transport_zero_outside φ z hzφ, mul_zero])
  have hflux := smallExponent_setIntegral_eq_of_zero_off
    (μ := volume) hD.measurableSet hVD
    (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      have hgradzero := smallExponent_gradP_zero_outside φ z
        (fun hz' => hz.2 (hφV hz'))
      simp [hgradzero])
  have hsource := smallExponent_setIntegral_eq_of_zero_off
    (μ := volume) hD.measurableSet hVD
    (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
      intro z hz
      rw [smallExponent_test_zero_outside φ z
        (fun hz' => hz.2 (hφV hz')), mul_zero])
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in D, f z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
    _ ≤ -∫ z in D, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in D, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := hineqD
    _ = -∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by rw [hflux, hsource]

private theorem smallExponent_isWeakSubsolution_restrict {d : ℕ}
    {D V : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D) (hV : IsOpen V)
    (hVD : V ⊆ D) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsub : GKEK.IsWeakSubsolution D A B S f) :
    GKEK.IsWeakSubsolution V A B S f := by
  rcases hsub with ⟨G, hsub⟩
  exact ⟨G, smallExponent_weakSubsolution_restrict hD hV hVD A B S f G hsub⟩

private theorem smallExponent_openCylinder_isOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  have hqcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
      -r ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (continuous_norm.comp hqcont) continuous_const).inter
          (isOpen_lt (continuous_norm.comp hpcont) continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p] using hOpen

private theorem smallExponent_cylinder_bounded {d : ℕ} (R : ℝ) (hR : 0 < R)
    (hR1 : R ≤ 1) :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ R ^ 3 := by
    simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ R := by
    simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 3
  rw [dist_zero_right]
  change ‖z‖ ≤ 3
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 3
    have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R - 1)]
    rw [abs_le]
    constructor <;> linarith
  · have hadd : GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p =
        GKEK.Phase.mk z.2.q z.2.p := by
      change WithLp.toLp 2 (z.2.q, 0) + WithLp.toLp 2 (0, z.2.p) =
        WithLp.toLp 2 (z.2.q, z.2.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    have hphase : z.2 = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      rw [hadd]
      change z.2 = WithLp.toLp 2 (WithLp.ofLp z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 3 := by
        have hR3 : R ^ 3 ≤ 1 := pow_le_one₀ hR.le hR1
        linarith [hq', hp', hR1, hR3]

private theorem smallExponent_cylinder_measure_lt_top {d : ℕ} (R : ℝ) (hR : 0 < R)
    (hR1 : R ≤ 1) :
    volume (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) < ⊤ :=
  (smallExponent_cylinder_bounded R hR hR1).measure_lt_top

private theorem smallExponent_summable_shifted_power (N : ℕ) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 2) ^ N * q ^ n) := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ N * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N hqnorm
  have hshift : Summable
      (fun n : ℕ => ((n : ℝ) + 1) ^ N * q ^ (n + 1)) := by
    have h := (summable_nat_add_iff 1).2 hbase
    simpa [Nat.cast_add] using h
  apply Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (hshift.mul_left ((2 : ℝ) ^ N * q⁻¹))
  intro n
  have hle : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hpow : ((n : ℝ) + 2) ^ N ≤ (2 * ((n : ℝ) + 1)) ^ N := by
    gcongr
  calc
    ((n : ℝ) + 2) ^ N * q ^ n ≤
        (2 * ((n : ℝ) + 1)) ^ N * q ^ n :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hq0.le n)
    _ = (2 : ℝ) ^ N * (((n : ℝ) + 1) ^ N * q ^ n) := by
      rw [mul_pow]
      ring
    _ = ((2 : ℝ) ^ N * q⁻¹) * (((n : ℝ) + 1) ^ N * q ^ (n + 1)) := by
      rw [pow_succ]
      field_simp [hq0.ne']

private theorem smallExponent_essSup_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hbound : ∀ᵐ x ∂μ, f x ≤ M) :
    eLpNormEssSup f μ ≤ ENNReal.ofReal M := by
  have hnorm : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal M := by
    filter_upwards [hnonneg, hbound] with x hx hxb
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
    exact ENNReal.ofReal_le_ofReal hxb
  exact eLpNormEssSup_le_of_ae_eNorm_bound hnorm

private theorem smallExponent_essSup_toReal_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hbound : ∀ᵐ x ∂μ, f x ≤ M) :
    (eLpNormEssSup f μ).toReal ≤ M := by
  have hess := smallExponent_essSup_le μ f M hM hnonneg hbound
  have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hess
  simpa only [ENNReal.toReal_ofReal hM] using hreal

private noncomputable def smallExponentRadius (r r' : ℝ) (n : ℕ) : ℝ :=
  r' - (r' - r) / ((n : ℝ) + 1)

private theorem smallExponent_radius_bounds {r r' : ℝ} (_hr : 0 < r) (hrr' : r < r')
    (n : ℕ) : r ≤ smallExponentRadius r r' n ∧ smallExponentRadius r r' n < r' := by
  have hδ : 0 < r' - r := sub_pos.mpr hrr'
  have hden : 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hdenpos : 0 < (n : ℝ) + 1 := by positivity
  have hdivpos : 0 < (r' - r) / ((n : ℝ) + 1) := div_pos hδ hdenpos
  have hdivle : (r' - r) / ((n : ℝ) + 1) ≤ r' - r := by
    rw [div_le_iff₀ hdenpos]
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hden)]
  constructor
  · dsimp [smallExponentRadius]
    linarith
  · dsimp [smallExponentRadius]
    linarith

private theorem smallExponent_radius_zero {r r' : ℝ} :
    smallExponentRadius r r' 0 = r := by
  simp [smallExponentRadius]

private theorem smallExponent_radius_gap {r r' : ℝ} (_hrr' : r < r') (n : ℕ) :
    smallExponentRadius r r' (n + 1) - smallExponentRadius r r' n =
      (r' - r) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  dsimp [smallExponentRadius]
  simp only [Nat.cast_add, Nat.cast_one]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private theorem smallExponent_moser_factor_poly {d : ℕ} {r r' CM : ℝ}
    (hr : 0 < r) (hrr' : r < r') (hCM : 0 < CM) (n : ℕ) :
    max 1 (CM *
      ((smallExponentRadius r r' (n + 1) - smallExponentRadius r r' n)⁻¹ ^ 3 *
        (smallExponentRadius r r' n)⁻¹ ^ 2) ^ (4 * (d : ℝ) + 1)) ≤
      (1 + CM * (((r' - r)⁻¹ ^ 3 * r⁻¹ ^ 2) ^ (4 * (d : ℝ) + 1))) *
        ((n : ℝ) + 2) ^ (6 * (4 * d + 1)) := by
  let ρ := smallExponentRadius r r'
  let δ : ℝ := r' - r
  let qn : ℝ := (n : ℝ) + 2
  let D0 : ℝ := δ⁻¹ ^ 3 * r⁻¹ ^ 2
  let e : ℝ := 4 * (d : ℝ) + 1
  let mNat : ℕ := 4 * d + 1
  let P : ℕ := 6 * mNat
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρn := smallExponent_radius_bounds hr hrr' n
  have hρnpos : 0 < ρ n := lt_of_lt_of_le hr hρn.1
  have hgap : 0 < ρ (n + 1) - ρ n := by
    rw [smallExponent_radius_gap hrr' n]
    positivity
  have hgapInv : (ρ (n + 1) - ρ n)⁻¹ ≤ δ⁻¹ * qn ^ 2 := by
    rw [smallExponent_radius_gap hrr' n]
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hn2 : 0 < qn := by dsimp [qn]; positivity
    have hEq : (δ / (((n : ℝ) + 1) * qn))⁻¹ =
        δ⁻¹ * (((n : ℝ) + 1) * qn) := by
      field_simp [hδ.ne', hn1.ne', hn2.ne']
    rw [hEq]
    have hnle : (n : ℝ) + 1 ≤ qn := by dsimp [qn]; linarith
    have hprod : ((n : ℝ) + 1) * qn ≤ qn ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnle) hn2.le]
    exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hδ.le)
  have hρInv : (ρ n)⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hρnpos hr).2 hρn.1
  have hbase :
      (ρ (n + 1) - ρ n)⁻¹ ^ 3 * (ρ n)⁻¹ ^ 2 ≤ D0 * qn ^ 6 := by
    have hgapPow : (ρ (n + 1) - ρ n)⁻¹ ^ 3 ≤ (δ⁻¹ * qn ^ 2) ^ 3 := by
      gcongr
    have hρPow : (ρ n)⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := by gcongr
    calc
      _ ≤ (δ⁻¹ * qn ^ 2) ^ 3 * r⁻¹ ^ 2 :=
        mul_le_mul hgapPow hρPow (by positivity) (by positivity)
      _ = D0 * qn ^ 6 := by
        dsimp [D0]
        rw [mul_pow, ← pow_mul]
        ring
  have hbaseNonneg : 0 ≤
      (ρ (n + 1) - ρ n)⁻¹ ^ 3 * (ρ n)⁻¹ ^ 2 := by positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hcoef :
      CM * ((ρ (n + 1) - ρ n)⁻¹ ^ 3 * (ρ n)⁻¹ ^ 2) ^ e ≤
        (CM * D0 ^ e) * qn ^ P := by
    have hpow := Real.rpow_le_rpow hbaseNonneg hbase he
    calc
      _ ≤ CM * (D0 * qn ^ 6) ^ e := mul_le_mul_of_nonneg_left hpow hCM.le
      _ = (CM * D0 ^ e) * qn ^ P := by
        rw [Real.mul_rpow (by positivity : 0 ≤ D0) (by positivity : 0 ≤ qn ^ 6)]
        have hpoly : (qn ^ 6) ^ e = qn ^ (P : ℝ) := by
          have heq : e = (mNat : ℝ) := by dsimp [e, mNat]; norm_num
          calc
            (qn ^ 6) ^ e = (qn ^ 6) ^ (mNat : ℝ) := by rw [heq]
            _ = (qn ^ 6) ^ mNat := by rw [Real.rpow_natCast]
            _ = qn ^ (6 * mNat) := by rw [← pow_mul]
            _ = qn ^ (P : ℝ) := by rw [← Real.rpow_natCast]
        rw [hpoly]
        rw [Real.rpow_natCast]
        ring
  have hDpow : 0 ≤ D0 ^ e := Real.rpow_nonneg (by positivity) e
  have hC0 : 0 ≤ CM * D0 ^ e := mul_nonneg hCM.le hDpow
  have hqn1 : 1 ≤ qn := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [qn]
    linarith
  have hpoly1 : 1 ≤ qn ^ P := one_le_pow₀ hqn1
  have hmax : max 1 (CM *
      ((ρ (n + 1) - ρ n)⁻¹ ^ 3 * (ρ n)⁻¹ ^ 2) ^ e) ≤
        (1 + CM * D0 ^ e) * qn ^ P := by
    apply max_le
    · calc
        1 ≤ qn ^ P := hpoly1
        _ ≤ (1 + CM * D0 ^ e) * qn ^ P := by
          nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hpoly1)]
    · calc
        CM * ((ρ (n + 1) - ρ n)⁻¹ ^ 3 * (ρ n)⁻¹ ^ 2) ^ e ≤
            (CM * D0 ^ e) * qn ^ P := hcoef
        _ ≤ (1 + CM * D0 ^ e) * qn ^ P := by
          nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hpoly1)]
  simpa [ρ, δ, D0, e, P, qn] using hmax

private theorem smallExponent_cylinderH_restrict {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f) :
    GKEK.IsKineticCylinderH r hr (0, GKEK.Phase.mk 0 0) f := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  have hQ : GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) :=
    smallExponent_cylinder_mono hr hR hrr
  have hμ : volume.restrict
      (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) ≤
        volume.restrict (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)) :=
    Measure.restrict_mono hQ le_rfl
  have hU : GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) :=
    smallExponent_openCylinder_mono hr hR hrr
  have hUopen := smallExponent_openCylinder_isOpen (d := d) R hR
  have hUopenSmall := smallExponent_openCylinder_isOpen (d := d) r hr
  refine ⟨G, hf.mono_measure hμ, hG.mono_measure hμ, ?_⟩
  exact smallExponent_weakGradient_restrict hUopen hUopenSmall hU f G hweak

private theorem smallExponent_interpolation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (ζ M X : ℝ) (hζ : 0 < ζ) (hζ2 : ζ < 2)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (hf : AEStronglyMeasurable f μ)
    (hTop : eLpNorm f ⊤ μ ≤ ENNReal.ofReal M)
    (hSmall : eLpNorm f (ENNReal.ofReal ζ) μ ≤ ENNReal.ofReal X) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal
      (M ^ (1 - ζ / 2) * X ^ (ζ / 2)) := by
  let θ : ℝ := ζ / 2
  let α' : ℝ := 1 - ζ / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hα : 0 < α' := by dsimp [α']; linarith
  have hsum : θ + α' = 1 := by dsimp [θ, α']; ring
  let g : α → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ θ
  let k : α → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ α'
  have hfNorm : AEStronglyMeasurable (fun x => ‖f x‖ₑ) μ :=
    hf.eNorm.aestronglyMeasurable
  have hg : AEStronglyMeasurable g μ := by
    dsimp [g]
    fun_prop
  have hk : AEStronglyMeasurable k μ := by
    dsimp [k]
    fun_prop
  have hprod : g * k = fun x => ‖f x‖ₑ := by
    funext x
    dsimp [g, k]
    by_cases hzero : ‖f x‖ₑ = 0
    · simp [hzero, hθ, hα]
    · rw [← ENNReal.rpow_add (x := ‖f x‖ₑ) θ α' hzero
        (by simp : ‖f x‖ₑ ≠ ⊤), hsum,
        ENNReal.rpow_one]
  have hHolderInst : ENNReal.HolderTriple 2 ⊤ 2 := by
    rw [ENNReal.holderTriple_iff]
    simp
  have hHolder : eLpNorm (g * k) 2 μ ≤ eLpNorm g 2 μ * eLpNorm k ⊤ μ :=
    @eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos α _ μ 2 ⊤ 2 g k
      (by norm_num) hHolderInst
  have hExp : (2 : ENNReal) * ENNReal.ofReal θ = ENNReal.ofReal ζ := by
    calc
      (2 : ENNReal) * ENNReal.ofReal θ = ENNReal.ofReal (2 : ℝ) *
          ENNReal.ofReal θ := by norm_num
      _ = ENNReal.ofReal (2 * θ) := by
        rw [← ENNReal.ofReal_mul (p := 2) (q := θ) (by norm_num : 0 ≤ (2 : ℝ))]
      _ = ENNReal.ofReal ζ := by
        congr 1
        dsimp [θ]
        ring
  have hgNorm : eLpNorm g 2 μ = eLpNorm f (ENNReal.ofReal ζ) μ ^ θ := by
    dsimp [g]
    rw [eLpNorm_eNorm_rpow f hf hθ]
    rw [hExp]
  have hkNorm : eLpNorm k ⊤ μ = eLpNorm f ⊤ μ ^ α' := by
    dsimp [k]
    rw [eLpNorm_eNorm_rpow f hf hα]
    rw [ENNReal.top_mul (ENNReal.ofReal_pos.mpr hα).ne']
  have hgBound : eLpNorm g 2 μ ≤ ENNReal.ofReal (X ^ θ) := by
    rw [hgNorm]
    calc
      eLpNorm f (ENNReal.ofReal ζ) μ ^ θ ≤ ENNReal.ofReal X ^ θ := by
        exact ENNReal.rpow_le_rpow hSmall (by positivity)
      _ = ENNReal.ofReal (X ^ θ) := ENNReal.ofReal_rpow_of_nonneg hX hθ.le
  have hkBound : eLpNorm k ⊤ μ ≤ ENNReal.ofReal (M ^ α') := by
    rw [hkNorm]
    calc
      eLpNorm f ⊤ μ ^ α' ≤ ENNReal.ofReal M ^ α' := by
        exact ENNReal.rpow_le_rpow hTop (by positivity)
      _ = ENNReal.ofReal (M ^ α') := ENNReal.ofReal_rpow_of_nonneg hM hα.le
  have hnorm : eLpNorm f 2 μ ≤ eLpNorm g 2 μ * eLpNorm k ⊤ μ := by
    calc
      eLpNorm f 2 μ = eLpNorm (fun x => ‖f x‖ₑ) 2 μ := by
        symm
        exact eLpNorm_eNorm f hf
      _ = eLpNorm (g * k) 2 μ := by rw [hprod]
      _ ≤ eLpNorm g 2 μ * eLpNorm k ⊤ μ := hHolder
  calc
    eLpNorm f 2 μ ≤ ENNReal.ofReal (X ^ θ) * ENNReal.ofReal (M ^ α') :=
      hnorm.trans (mul_le_mul hgBound hkBound (by positivity) (by positivity))
    _ = ENNReal.ofReal (M ^ α' * X ^ θ) := by
      rw [mul_comm (ENNReal.ofReal (X ^ θ)) (ENNReal.ofReal (M ^ α'))]
      rw [← ENNReal.ofReal_mul (p := M ^ α') (q := X ^ θ)
        (Real.rpow_nonneg hM _)]
    _ = ENNReal.ofReal (M ^ (1 - ζ / 2) * X ^ (ζ / 2)) := by
      rfl

private theorem smallExponent_young_absorb (θ m x y : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    m * x ^ (1 - θ) * y ^ θ ≤
      (1 - θ) * x + θ * (m ^ (θ⁻¹)) * y := by
  let α : ℝ := 1 - θ
  have hα : 0 < α := by dsimp [α]; linarith
  have hα0 : 0 ≤ α := hα.le
  have hsum : α + θ = 1 := by dsimp [α]; ring
  have hmPow : 0 ≤ m ^ (θ⁻¹) := Real.rpow_nonneg hm _
  have hAM := Real.geom_mean_le_arith_mean2_weighted hα0 hθ.le
    hx (mul_nonneg hmPow hy) hsum
  have hpow : (m ^ (θ⁻¹)) ^ θ = m := by
    rw [← Real.rpow_mul hm (θ⁻¹) θ]
    have hmul : θ⁻¹ * θ = 1 := by field_simp [hθ.ne']
    rw [hmul, Real.rpow_one]
  calc
    m * x ^ α * y ^ θ = x ^ α * (m ^ (θ⁻¹) * y) ^ θ := by
      rw [Real.mul_rpow hmPow hy]
      rw [hpow]
      ring
    _ ≤ α * x + θ * (m ^ (θ⁻¹) * y) := hAM
    _ = (1 - θ) * x + θ * (m ^ (θ⁻¹)) * y := by
      dsimp [α]
      ring

private theorem smallExponent_sequence_iteration (α b M : ℝ) (a k : ℕ → ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hb : 0 ≤ b)
    (hbound : ∀ n, a n ≤ M) (hk : ∀ n, 0 ≤ k n)
    (hsum : Summable (fun n => α ^ n * k n))
    (hrec : ∀ n, a n ≤ α * a (n + 1) + b * k n) :
    a 0 ≤ b * ∑' n, α ^ n * k n := by
  have hunroll (n : ℕ) :
      a 0 ≤ α ^ n * a n + b * ∑ i ∈ Finset.range n, α ^ i * k i := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep := mul_le_mul_of_nonneg_left (hrec n) (pow_nonneg hα0 n)
        calc
          a 0 ≤ α ^ n * a n + b * ∑ i ∈ Finset.range n, α ^ i * k i := ih
          _ ≤ α ^ n * (α * a (n + 1) + b * k n) +
                b * ∑ i ∈ Finset.range n, α ^ i * k i :=
              add_le_add_left hstep (b * ∑ i ∈ Finset.range n, α ^ i * k i)
          _ = α ^ (n + 1) * a (n + 1) +
                b * ∑ i ∈ Finset.range (n + 1), α ^ i * k i := by
              rw [Finset.sum_range_succ]
              rw [pow_succ]
              ring
  have hlimPow : Tendsto (fun n : ℕ => α ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hlim : Tendsto
      (fun n : ℕ => α ^ n * M + b * ∑' n, α ^ n * k n) atTop
      (nhds (b * ∑' n, α ^ n * k n)) := by
    simpa using (hlimPow.mul_const M).add_const (b * ∑' n, α ^ n * k n)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro n
  have hpartial := hsum.sum_le_tsum (Finset.range n) (by
    intro i hi
    exact mul_nonneg (pow_nonneg hα0 _) (hk _))
  calc
    a 0 ≤ α ^ n * a n + b * ∑ i ∈ Finset.range n, α ^ i * k i := hunroll n
    _ ≤ α ^ n * M + b * ∑' n, α ^ n * k n := add_le_add
      (mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg hα0 n))
      (mul_le_mul_of_nonneg_left hpartial hb)

set_option linter.style.haveILetI false in
/-- **The small exponents step in the proof of the local upper bound for kinetic subsolutions**. The
proof first establishes a finite intermediate bound, then uses the nested-radius interpolation
iteration described in the. -/
theorem smallExponentLocalBound {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) (ζ r R : ℝ)
    (hζ : 0 < ζ) (hζ2 : ζ < 2) (hR : 0 < R) (hR1 : R ≤ 1)
    (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)) A B S f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        let QR : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
        let r' : ℝ := (r + R) / 2
        let Qr' : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder r' (by dsimp [r']; linarith)
            (0, GKEK.Phase.mk 0 0)
        (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict Qr', f z ≤ M) ∧
          ∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)),
            f z ≤ C * ((eLpNorm f (ENNReal.ofReal ζ) (volume.restrict QR)).toReal +
              (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
  obtain ⟨CM, hCM, hmoser⟩ := moserLocalBound (d := d) hd lam Λ
  let r' : ℝ := (r + R) / 2
  have hr'pos : 0 < r' := by dsimp [r']; linarith
  have hr'R : r' < R := by dsimp [r']; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'le : r' ≤ R := le_of_lt hr'R
  let θ : ℝ := ζ / 2
  let α : ℝ := 1 - θ
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  let mNat : ℕ := 4 * d + 1
  let P : ℕ := 6 * mNat
  have hmExp : (mNat : ℝ) = 4 * (d : ℝ) + 1 := by
    dsimp [mNat]
    norm_num
  have hPθ : 0 < (P : ℝ) / θ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((P : ℝ) / θ)
  have hPθN : (P : ℝ) / θ ≤ (N : ℝ) := le_of_lt hN
  let D0 : ℝ := (r' - r)⁻¹ ^ 3 * r⁻¹ ^ 2
  have hD0 : 0 < D0 := by dsimp [D0]; positivity
  let K0 : ℝ := 1 + CM * D0 ^ (mNat : ℝ)
  have hK01 : 1 ≤ K0 := by
    dsimp [K0]
    have hpow : 0 ≤ D0 ^ (mNat : ℝ) := Real.rpow_nonneg hD0.le (mNat : ℝ)
    nlinarith [mul_nonneg hCM.le hpow]
  have hK0 : 0 < K0 := lt_of_lt_of_le (by norm_num) hK01
  let B0 : ℝ := 2 * K0 ^ (θ⁻¹)
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  have hseries : Summable
      (fun n : ℕ => α ^ n * ((n : ℝ) + 2) ^ N) := by
    simpa [mul_comm] using smallExponent_summable_shifted_power N α hα hα1
  let T : ℝ := ∑' n : ℕ, α ^ n * ((n : ℝ) + 2) ^ N
  have hT : 0 ≤ T := by
    dsimp [T]
    exact tsum_nonneg (by intro n; positivity)
  let Csmall : ℝ := B0 * T + 1
  have hCsmall : 0 < Csmall := by dsimp [Csmall]; positivity
  refine ⟨Csmall, hCsmall, ?_⟩
  intro A B S f hcoef hH hsub hnonneg
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
  let Qr' : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r' hr'pos (0, GKEK.Phase.mk 0 0)
  let μR : Measure (ℝ × GKEK.Phase d) := volume.restrict QR
  have hQRfinite : volume QR < ⊤ := smallExponent_cylinder_measure_lt_top R hR hR1
  letI smallExponentFiniteQR : IsFiniteMeasure μR := ⟨by simpa [μR] using hQRfinite⟩
  rcases hH with ⟨G, hfMem, hGMem, hgrad⟩
  have hHready : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f :=
    ⟨G, hfMem, hGMem, hgrad⟩
  have hSglobal : MemLp S ⊤ volume := by
    have hS := hcoef.2.2.2.2.2.2
    change MemLp S ⊤ (volume.restrict Set.univ) at hS
    simpa using hS
  have hμRle : μR ≤ volume := by dsimp [μR]; exact Measure.restrict_le_self
  have hSQR : MemLp S ⊤ μR := hSglobal.mono_measure hμRle
  let L : ℝ := (eLpNorm S ⊤ μR).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLfinite : eLpNorm S ⊤ μR ≠ ⊤ := hSQR.eLpNorm_lt_top.ne
  have hLnorm : eLpNorm S ⊤ μR = ENNReal.ofReal L := by
    dsimp [L]
    exact (ENNReal.ofReal_toReal hLfinite).symm
  have hFζ : MemLp f (ENNReal.ofReal ζ) μR := by
    have hfMemQR : MemLp f 2 μR := by simpa [μR, QR] using hfMem
    have hζle : ENNReal.ofReal ζ ≤ (2 : ENNReal) := by
      calc
        ENNReal.ofReal ζ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hζ2.le
        _ = (2 : ENNReal) := by norm_num
    exact hfMemQR.mono_exponent hζle
  let X : ℝ := (eLpNorm f (ENNReal.ofReal ζ) μR).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hXfinite : eLpNorm f (ENNReal.ofReal ζ) μR ≠ ⊤ := hFζ.eLpNorm_lt_top.ne
  have hXnorm : eLpNorm f (ENNReal.ofReal ζ) μR = ENNReal.ofReal X := by
    dsimp [X]
    exact (ENNReal.ofReal_toReal hXfinite).symm
  obtain hmid := hmoser R r' hR hR1 hr'pos hr'R A B S f hcoef hHready hsub hnonneg
  have hQsubset : GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆ QR := by
    exact smallExponent_cylinder_mono hr hR hrR.le
  have hrestrict : volume.restrict
      (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) ≤
        volume.restrict QR :=
    Measure.restrict_mono hQsubset le_rfl
  have hnonnegQr : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)), 0 ≤ f z :=
    MeasureTheory.ae_mono hrestrict hnonneg
  let M0 : ℝ := CM * Real.rpow ((R - r')⁻¹ ^ 3 * r'⁻¹ ^ 2) (4 * (d : ℝ) + 1) *
    ((eLpNorm f 2 μR).toReal + L)
  have hM0 : 0 ≤ M0 := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact hCM.le
      · exact Real.rpow_nonneg (by positivity) _
    · exact add_nonneg ENNReal.toReal_nonneg hL
  have hmidQr' : ∀ᵐ z ∂volume.restrict Qr', f z ≤ M0 := by
    simpa [QR, Qr', M0, L, μR] using hmid
  let ρ : ℕ → ℝ := smallExponentRadius r r'
  have hρbounds (n : ℕ) : r ≤ ρ n ∧ ρ n < r' := by
    simpa [ρ] using smallExponent_radius_bounds hr hrr' n
  have hρpos (n : ℕ) : 0 < ρ n := lt_of_lt_of_le hr (hρbounds n).1
  have hρleR (n : ℕ) : ρ n ≤ R := (hρbounds n).2.le.trans hr'le
  have hρgap (n : ℕ) : ρ (n + 1) - ρ n > 0 := by
    rw [show ρ (n + 1) - ρ n =
      (r' - r) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by
        simpa [ρ] using smallExponent_radius_gap hrr' n]
    positivity
  let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun n =>
    GKEK.kineticCylinder (ρ n) (hρpos n) (0, GKEK.Phase.mk 0 0)
  let μ : ℕ → Measure (ℝ × GKEK.Phase d) := fun n => volume.restrict (Q n)
  have hQsubsetR (n : ℕ) : Q n ⊆ QR := by
    exact smallExponent_cylinder_mono (hρpos n) hR (hρleR n)
  have hμleR (n : ℕ) : μ n ≤ μR := by
    dsimp [μ, μR]
    exact Measure.restrict_mono_set volume (hQsubsetR n)
  have hnonnegN (n : ℕ) : ∀ᵐ z ∂μ n, 0 ≤ f z :=
    MeasureTheory.ae_mono (hμleR n) hnonneg
  have hQsubsetMid (n : ℕ) : Q n ⊆ Qr' := by
    exact smallExponent_cylinder_mono (hρpos n) hr'pos (hρbounds n).2.le
  have hmidN (n : ℕ) : ∀ᵐ z ∂μ n, f z ≤ M0 :=
    MeasureTheory.ae_mono (Measure.restrict_mono_set volume (hQsubsetMid n)) hmidQr'
  have hfMemQR : MemLp f 2 μR := by simpa [μR, QR] using hfMem
  have hfMemN (n : ℕ) : MemLp f 2 (μ n) := (hfMemQR.mono_measure (hμleR n))
  have hfMeasN (n : ℕ) : AEStronglyMeasurable f (μ n) := (hfMemN n).aestronglyMeasurable
  let a : ℕ → ℝ := fun n => (eLpNormEssSup f (μ n)).toReal
  have haNonneg (n : ℕ) : 0 ≤ a n := ENNReal.toReal_nonneg
  have haBound (n : ℕ) : a n ≤ M0 :=
    smallExponent_essSup_toReal_le (μ n) f M0 hM0 (hnonnegN n) (hmidN n)
  let coeff : ℕ → ℝ := fun n => CM *
    ((ρ (n + 1) - ρ n)⁻¹ ^ 3 * (ρ n)⁻¹ ^ 2) ^ (mNat : ℝ)
  let Kn : ℕ → ℝ := fun n => max 1 (coeff n)
  let k : ℕ → ℝ := fun n => 2 * (Kn n) ^ (θ⁻¹)
  have hKn1 (n : ℕ) : 1 ≤ Kn n := le_max_left _ _
  have hKnpos (n : ℕ) : 0 < Kn n := lt_of_lt_of_le (by norm_num) (hKn1 n)
  have hKnnonneg (n : ℕ) : 0 ≤ Kn n := (hKnpos n).le
  have hkNonneg (n : ℕ) : 0 ≤ k n := by dsimp [k]; positivity
  have hKnpoly (n : ℕ) : Kn n ≤ K0 * ((n : ℝ) + 2) ^ P := by
    simpa [Kn, coeff, K0, D0, mNat, P, hmExp] using
      (smallExponent_moser_factor_poly (d := d) hr hrr' hCM n)
  have hkpoly (n : ℕ) : k n ≤ B0 * ((n : ℝ) + 2) ^ N := by
    let qn : ℝ := (n : ℝ) + 2
    have hqn1 : 1 ≤ qn := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      change (1 : ℝ) ≤ (n : ℝ) + 2
      linarith
    have hpow : (Kn n) ^ (θ⁻¹) ≤ (K0 * qn ^ P) ^ (θ⁻¹) :=
      Real.rpow_le_rpow (hKnnonneg n) (by simpa [qn] using hKnpoly n)
        (inv_nonneg.mpr hθ.le)
    have hpolyExp : (qn ^ P) ^ (θ⁻¹) = qn ^ ((P : ℝ) / θ) := by
      calc
        (qn ^ P) ^ (θ⁻¹) = (qn ^ (P : ℝ)) ^ (θ⁻¹) := by rw [← Real.rpow_natCast]
        _ = qn ^ ((P : ℝ) * θ⁻¹) := by
          rw [← Real.rpow_mul (le_trans (by norm_num) hqn1)]
        _ = qn ^ ((P : ℝ) / θ) := by rw [div_eq_mul_inv]
    have hpolyN : qn ^ ((P : ℝ) / θ) ≤ qn ^ N := by
      calc
        qn ^ ((P : ℝ) / θ) ≤ qn ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hqn1 hPθN
        _ = qn ^ N := Real.rpow_natCast qn N
    calc
      k n = 2 * (Kn n) ^ (θ⁻¹) := rfl
      _ ≤ 2 * (K0 * qn ^ P) ^ (θ⁻¹) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = B0 * qn ^ ((P : ℝ) / θ) := by
        rw [Real.mul_rpow hK0.le (pow_nonneg (le_trans (by norm_num) hqn1) P), hpolyExp]
        dsimp [B0]
        ring
      _ ≤ B0 * qn ^ N := mul_le_mul_of_nonneg_left hpolyN hB0.le
  have hksum : Summable (fun n => α ^ n * k n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hα.le n) (hkNonneg n))
      ?_ (hseries.mul_left B0)
    intro n
    calc
      α ^ n * k n ≤ α ^ n * (B0 * ((n : ℝ) + 2) ^ N) :=
        mul_le_mul_of_nonneg_left (hkpoly n) (pow_nonneg hα.le n)
      _ = B0 * (α ^ n * ((n : ℝ) + 2) ^ N) := by ring
  have hmajor (n : ℕ) : α ^ n * k n ≤ B0 * (α ^ n * ((n : ℝ) + 2) ^ N) := by
    calc
      α ^ n * k n ≤ α ^ n * (B0 * ((n : ℝ) + 2) ^ N) :=
        mul_le_mul_of_nonneg_left (hkpoly n) (pow_nonneg hα.le n)
      _ = B0 * (α ^ n * ((n : ℝ) + 2) ^ N) := by ring
  have hTactual : (∑' n : ℕ, α ^ n * k n) ≤ B0 * T := by
    calc
      (∑' n : ℕ, α ^ n * k n) ≤
          ∑' n : ℕ, B0 * (α ^ n * ((n : ℝ) + 2) ^ N) :=
        hksum.tsum_le_tsum hmajor (hseries.mul_left B0)
      _ = B0 * T := by rw [tsum_mul_left]
  have hθinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1.le
  have hrec (n : ℕ) : a n ≤ α * a (n + 1) + (X + L) * k n := by
    let qin : ℝ := ρ n
    let qout : ℝ := ρ (n + 1)
    have hgapPos : qin < qout := sub_pos.mp (hρgap n)
    have hQoutSub : Q (n + 1) ⊆ QR := hQsubsetR (n + 1)
    have hQinOut : Q n ⊆ Q (n + 1) := by
      exact smallExponent_cylinder_mono (hρpos n) (hρpos (n + 1)) hgapPos.le
    have hμinOut : μ n ≤ μ (n + 1) := by
      dsimp [μ]
      exact Measure.restrict_mono_set volume hQinOut
    have hHout : GKEK.IsKineticCylinderH qout (hρpos (n + 1))
        (0, GKEK.Phase.mk 0 0) f :=
      smallExponent_cylinderH_restrict (hρpos (n + 1)) hR (hρleR (n + 1)) f hHready
    have hUopenR : IsOpen (GKEK.kineticOpenCylinder R hR
        (0, GKEK.Phase.mk 0 0)) := smallExponent_openCylinder_isOpen (d := d) R hR
    have hUopenOut : IsOpen (GKEK.kineticOpenCylinder qout (hρpos (n + 1))
        (0, GKEK.Phase.mk 0 0)) :=
      smallExponent_openCylinder_isOpen (d := d) qout (hρpos (n + 1))
    have hUinR : GKEK.kineticOpenCylinder qout (hρpos (n + 1))
        (0, GKEK.Phase.mk 0 0) ⊆
          GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) :=
      smallExponent_openCylinder_mono (d := d) (hρpos (n + 1)) hR (hρleR (n + 1))
    have hsubOut : GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder qout (hρpos (n + 1))
          (0, GKEK.Phase.mk 0 0)) A B S f :=
      smallExponent_isWeakSubsolution_restrict hUopenR hUopenOut hUinR A B S f hsub
    have hnonnegOut : ∀ᵐ z ∂μ (n + 1), 0 ≤ f z :=
      MeasureTheory.ae_mono (hμleR (n + 1)) hnonneg
    have hMoser := hmoser qout qin (hρpos (n + 1))
      (le_trans (hρleR (n + 1)) hR1) (hρpos n) hgapPos A B S f hcoef hHout hsubOut hnonnegOut
    have hMoserPoint : ∀ᵐ z ∂μ n,
        f z ≤ coeff n * ((eLpNorm f 2 (μ (n + 1))).toReal +
          (eLpNorm S ⊤ (μ (n + 1))).toReal) := by
      simpa [μ, Q, qin, qout, coeff, ρ, hmExp] using hMoser
    have hEssOutBound := smallExponent_essSup_le (μ (n + 1)) f M0 hM0
      (hnonnegN (n + 1)) (hmidN (n + 1))
    have hEssOutFinite : eLpNormEssSup f (μ (n + 1)) < ⊤ :=
      lt_of_le_of_lt hEssOutBound ENNReal.ofReal_lt_top
    have hTopOut : eLpNorm f ⊤ (μ (n + 1)) ≤ ENNReal.ofReal (a (n + 1)) := by
      calc
        eLpNorm f ⊤ (μ (n + 1)) = eLpNormEssSup f (μ (n + 1)) :=
          eLpNorm_exponent_top (hfMeasN (n + 1))
        _ ≤ ENNReal.ofReal (a (n + 1)) := by
          dsimp [a]
          exact le_of_eq (ENNReal.ofReal_toReal hEssOutFinite.ne).symm
    have hsmallOut : eLpNorm f (ENNReal.ofReal ζ) (μ (n + 1)) ≤ ENNReal.ofReal X := by
      calc
        eLpNorm f (ENNReal.ofReal ζ) (μ (n + 1)) ≤
            eLpNorm f (ENNReal.ofReal ζ) μR := eLpNorm_mono_measure f (hμleR (n + 1))
        _ = ENNReal.ofReal X := hXnorm
    have hL2Out := smallExponent_interpolation (μ (n + 1)) f ζ (a (n + 1)) X
      hζ hζ2 (haNonneg (n + 1)) hX (hfMeasN (n + 1)) hTopOut hsmallOut
    have hL2real : (eLpNorm f 2 (μ (n + 1))).toReal ≤
        a (n + 1) ^ α * X ^ θ := by
      calc
        (eLpNorm f 2 (μ (n + 1))).toReal ≤
            (ENNReal.ofReal (a (n + 1) ^ (1 - ζ / 2) * X ^ (ζ / 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2Out
        _ = a (n + 1) ^ α * X ^ θ := by
          rw [ENNReal.toReal_ofReal (by positivity)]
    have hSOut : eLpNorm S ⊤ (μ (n + 1)) ≤ ENNReal.ofReal L := by
      calc
        eLpNorm S ⊤ (μ (n + 1)) ≤ eLpNorm S ⊤ μR := eLpNorm_mono_measure S (hμleR (n + 1))
        _ = ENNReal.ofReal L := hLnorm
    have hSreal : (eLpNorm S ⊤ (μ (n + 1))).toReal ≤ L := by
      calc
        _ ≤ (ENNReal.ofReal L).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSOut
        _ = L := ENNReal.toReal_ofReal hL
    have hsumOut : (eLpNorm f 2 (μ (n + 1))).toReal +
        (eLpNorm S ⊤ (μ (n + 1))).toReal ≤ a (n + 1) ^ α * X ^ θ + L :=
      add_le_add hL2real hSreal
    have hcoeffNonneg : 0 ≤ coeff n := by dsimp [coeff]; positivity
    have hpoint : ∀ᵐ z ∂μ n,
        f z ≤ Kn n * (a (n + 1) ^ α * X ^ θ + L) := by
      filter_upwards [hMoserPoint] with z hz
      calc
        f z ≤ coeff n * ((eLpNorm f 2 (μ (n + 1))).toReal +
            (eLpNorm S ⊤ (μ (n + 1))).toReal) := hz
        _ ≤ coeff n * (a (n + 1) ^ α * X ^ θ + L) :=
          mul_le_mul_of_nonneg_left hsumOut hcoeffNonneg
        _ ≤ Kn n * (a (n + 1) ^ α * X ^ θ + L) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (coeff n)) (by positivity)
    have hKnPowNonneg : 0 ≤ (Kn n) ^ (θ⁻¹) := Real.rpow_nonneg (hKnnonneg n) _
    have hyoung := smallExponent_young_absorb θ (Kn n) (a (n + 1)) X
      hθ hθ1 (hKnnonneg n) (haNonneg (n + 1)) hX
    have hKnPowLower : Kn n ≤ (Kn n) ^ (θ⁻¹) := by
      calc
        Kn n = (Kn n) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (Kn n) ^ (θ⁻¹) := Real.rpow_le_rpow_of_exponent_le (hKn1 n) hθinv
    have hbound := smallExponent_essSup_toReal_le (μ n) f
      (Kn n * (a (n + 1) ^ α * X ^ θ + L))
      (mul_nonneg (hKnnonneg n) (add_nonneg
        (mul_nonneg (Real.rpow_nonneg (haNonneg (n + 1)) _) (Real.rpow_nonneg hX _)) hL))
      (hnonnegN n) hpoint
    have hcoefBound : a n ≤ Kn n * (a (n + 1) ^ α * X ^ θ + L) := by
      simpa [a] using hbound
    have hyoung' : Kn n * (a (n + 1) ^ α * X ^ θ) ≤
        α * a (n + 1) + θ * (Kn n) ^ (θ⁻¹) * X := by
      calc
        Kn n * (a (n + 1) ^ α * X ^ θ) =
            Kn n * a (n + 1) ^ (1 - θ) * X ^ θ := by
              rw [show α = 1 - θ by dsimp [α]]
              ring
        _ ≤ (1 - θ) * a (n + 1) + θ * (Kn n) ^ (θ⁻¹) * X := hyoung
        _ = α * a (n + 1) + θ * (Kn n) ^ (θ⁻¹) * X := by
          rw [show α = 1 - θ by dsimp [α]]
    have hsource : Kn n * L ≤ (Kn n) ^ (θ⁻¹) * L :=
      mul_le_mul_of_nonneg_right hKnPowLower hL
    calc
      a n ≤ Kn n * (a (n + 1) ^ α * X ^ θ + L) := hcoefBound
      _ = Kn n * (a (n + 1) ^ α * X ^ θ) + Kn n * L := by ring
      _ ≤ α * a (n + 1) + θ * (Kn n) ^ (θ⁻¹) * X +
            (Kn n) ^ (θ⁻¹) * L := add_le_add hyoung' hsource
      _ ≤ α * a (n + 1) + 2 * (Kn n) ^ (θ⁻¹) * (X + L) := by
        have hθle : θ ≤ 1 := hθ1.le
        nlinarith [mul_nonneg hKnPowNonneg hX,
          mul_nonneg hKnPowNonneg hL]
      _ = α * a (n + 1) + (X + L) * k n := by dsimp [k]; ring
  have hiter := smallExponent_sequence_iteration α (X + L) M0 a k
    hα.le hα1 (add_nonneg hX hL) haBound hkNonneg hksum hrec
  have hseriesC : B0 * T ≤ Csmall := by dsimp [Csmall]; linarith
  have ha0 : a 0 ≤ Csmall * (X + L) := by
    calc
      a 0 ≤ (X + L) * ∑' n : ℕ, α ^ n * k n := hiter
      _ ≤ (X + L) * (B0 * T) := mul_le_mul_of_nonneg_left hTactual (add_nonneg hX hL)
      _ = (B0 * T) * (X + L) := by ring
      _ ≤ Csmall * (X + L) :=
        mul_le_mul_of_nonneg_right hseriesC (add_nonneg hX hL)
  have hEss0Bound := smallExponent_essSup_le (μ 0) f M0 hM0
    (hnonnegN 0) (hmidN 0)
  have hEss0Finite : eLpNormEssSup f (μ 0) < ⊤ :=
    lt_of_le_of_lt hEss0Bound ENNReal.ofReal_lt_top
  have hEss0Eq : eLpNormEssSup f (μ 0) = ENNReal.ofReal (a 0) := by
    dsimp [a]
    exact (ENNReal.ofReal_toReal hEss0Finite.ne).symm
  have htopAe : ∀ᵐ z ∂μ 0, ‖f z‖ₑ ≤ ENNReal.ofReal (a 0) := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ 0)] with z hz
    rw [hEss0Eq] at hz
    exact hz
  have hAbsAe : ∀ᵐ z ∂μ 0, |f z| ≤ a 0 := by
    filter_upwards [htopAe] with z hz
    have hz' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal (haNonneg 0)] using hz'
  have hρ0 : ρ 0 = r := by
    simpa [ρ] using smallExponent_radius_zero (r := r) (r' := r')
  have hQ0 : Q 0 = GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
    simp [Q, hρ0]
  have hμ0 : μ 0 = volume.restrict
      (GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)) := by
    simp [μ, hQ0]
  have hAbsTarget : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)), |f z| ≤ a 0 := by
    simpa [hμ0] using hAbsAe
  have hfinalAE : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)),
      f z ≤ Csmall * (X + L) := by
    filter_upwards [hnonnegQr, hAbsTarget] with z hz hza
    calc
      f z ≤ |f z| := le_abs_self _
      _ ≤ a 0 := hza
      _ ≤ Csmall * (X + L) := ha0
  refine ⟨⟨M0, hM0, ?_⟩, ?_⟩
  · simpa [QR, Qr', M0, L, μR] using hmid
  · simpa [X, L, μR] using hfinalAE

end GKEK.Internal.Regularity

end
