/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmCCriticalSelection
public import GeometricKineticEK.Helper.Regularity.KrLemExpand

/-! # Expansion in the enlarged covering cylinders -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private theorem cExpansionTestZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (_hφ : HasCompactSupport φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  exact hz (subset_tsupport φ (Function.mem_support.2 hne))

private theorem cExpansionSetIntegralRestrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {U V : Set α} (hU : MeasurableSet U) (hVU : V ⊆ U)
    (F : α → ℝ) (hF : ∀ x ∈ U \ V, F x = 0) :
    ∫ x in U, F x ∂μ = ∫ x in V, F x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU hF

private theorem cExpansionPartialZeroOutside {d : ℕ}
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


private theorem cExpansionWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  rcases hG with ⟨hU, hGmeas, hfLoc, hGLoc, htest⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hfLoc K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have hid := htest φ hφ hφU i
    have hleft := cExpansionSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) (by
        intro z hz
        have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
        rw [cExpansionPartialZeroOutside φ z i hzφ, mul_zero])
    have hright := cExpansionSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => G z i * φ z) (by
        intro z hz
        rw [cExpansionTestZeroOutside φ hφ.2 z
          (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      ∫ z in V, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in U, G z i * φ z ∂volume := hid
      _ = -∫ z in V, G z i * φ z ∂volume := by rw [hright]

private theorem cExpansionWeakSupersolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hweak : GKEK.IsWeakSupersolution U A B (fun _ => 0) f) :
    GKEK.IsWeakSupersolution V A B (fun _ => 0) f := by
  rcases hweak with ⟨G, hG, hineq⟩
  refine ⟨G, cExpansionWeakGradientRestrict hV hVU hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have hineqU := hineq φ hφ hφU hφnonneg
  have htrans := cExpansionSetIntegralRestrict (μ := volume) hU.measurableSet hVU
    (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      have hzero : GKEK.kineticTransport φ z = 0 := by
        have hderiv := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
        by_contra hne
        exact hzφ (hderiv.1.2 (subset_tsupport _ (Function.mem_support.2 hne)))
      rw [hzero, mul_zero])
  have hflux := cExpansionSetIntegralRestrict (μ := volume) hU.measurableSet hVU
    (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      have hzero : GKEK.gradP φ z = 0 := by
        have hderiv := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
        by_contra hne
        exact hzφ (hderiv.2.2 (subset_tsupport _ (Function.mem_support.2 hne)))
      simp [hzero])
  have hdrift := cExpansionSetIntegralRestrict (μ := volume) hU.measurableSet hVU
    (fun z => (inner ℝ (B z) (G z) + 0) * φ z) (by
      intro z hz
      rw [cExpansionTestZeroOutside φ hφ.2 z
        (fun hz' => hz.2 (hφV hz')), mul_zero])
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [htrans]
    _ ≥ -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + 0) * φ z ∂volume := hineqU
    _ = -∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + 0) * φ z ∂volume := by rw [hflux, hdrift]

private theorem cExpansionScaleWeakGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (c : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => c * f z)
      (fun z => c • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hfScaleLp : GKEK.LocallyMemLpOn volume U (fun z => c * f z) := by
    intro K hK hKU
    simpa [smul_eq_mul] using (hfLp K hK hKU).const_mul c
  have hGScaleLp : GKEK.LocallyMemLpOn volume U (fun z => c • G z) := by
    intro K hK hKU
    exact (hGLp K hK hKU).const_smul c
  refine ⟨hU, hGmeas.const_smul c, hfScaleLp, hGScaleLp, ?_⟩
  intro φ hφ hφU i
  have hleft : (fun z => (c * f z) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => c • (f z * GKEK.spacetimeMomentumPartial φ i z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hright : (fun z => (c • G z) i * φ z) =
      fun z => c • (G z i * φ z) := by
    funext z
    simp [smul_eq_mul]
    ring
  calc
    ∫ z in U, (c * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        c • ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hleft, integral_smul]
    _ = -∫ z in U, (c • G z) i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hright, integral_smul]
      simp

private theorem cExpansionScaleCylinderH {d : ℕ} (r : ℝ) (hr : 0 < r)
    (w : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH r hr w f) (c : ℝ) :
    GKEK.IsKineticCylinderH r hr w (fun z => c * f z) := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  refine ⟨c • G, ?_, ?_, cExpansionScaleWeakGradient _ _ G hweak c⟩
  · simpa using hf.const_mul c
  · exact hG.const_smul c

private theorem cExpansionScaleWeakSupersolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hweak : GKEK.IsWeakSupersolution U A B (fun _ => 0) f)
    (c : ℝ) (hc : 0 ≤ c) :
    GKEK.IsWeakSupersolution U A B (fun _ => 0) (fun z => c * f z) := by
  rcases hweak with ⟨G, hG, hineq⟩
  refine ⟨(fun z => c • G z), cExpansionScaleWeakGradient U f G hG c, ?_⟩
  intro φ hφ hφU hφnonneg
  have hleft : (fun z => (c * f z) * GKEK.kineticTransport φ z) =
      fun z => c • (f z * GKEK.kineticTransport φ z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hflux : (fun z => inner ℝ (A z (c • G z)) (GKEK.gradP φ z)) =
      fun z => c • inner ℝ (A z (G z)) (GKEK.gradP φ z) := by
    funext z
    simp [real_inner_smul_left, smul_eq_mul]
  have hdrift :
      (fun z => (inner ℝ (B z) (c • G z) + 0) * φ z) =
        fun z => c • ((inner ℝ (B z) (G z) + 0) * φ z) := by
    funext z
    simp [real_inner_smul_right, smul_eq_mul]
    ring
  have hineq' := hineq φ hφ hφU hφnonneg
  have hleftI :
      ∫ z in U, (c * f z) * GKEK.kineticTransport φ z ∂volume =
        c * ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by
    rw [hleft, integral_smul, smul_eq_mul]
  have hfluxI :
      ∫ z in U, inner ℝ (A z (c • G z)) (GKEK.gradP φ z) ∂volume =
        c * ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
    rw [hflux, integral_smul, smul_eq_mul]
  have hdriftI :
      ∫ z in U, (inner ℝ (B z) (c • G z) + 0) * φ z ∂volume =
        c * ∫ z in U, (inner ℝ (B z) (G z) + 0) * φ z ∂volume := by
    rw [hdrift, integral_smul, smul_eq_mul]
  calc
    -∫ z in U, (c * f z) * GKEK.kineticTransport φ z ∂volume =
        c * (-∫ z in U, f z * GKEK.kineticTransport φ z ∂volume) := by rw [hleftI]; ring
    _ ≥ c * (-∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + 0) * φ z ∂volume) :=
      mul_le_mul_of_nonneg_left hineq' hc
    _ = -∫ z in U, inner ℝ (A z (c • G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (c • G z) + 0) * φ z ∂volume := by
      rw [hfluxI, hdriftI]
      ring

private theorem cExpansionOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (w : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr w) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | w.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < w.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqcoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous fun z : ℝ × GKEK.Phase d => WithLp.fst z.2
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous fun z : ℝ × GKEK.Phase d => WithLp.snd z.2
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hq : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - w.2.q - (z.1 - w.1) • w.2.p‖ := by
    exact continuous_norm.comp
      ((hqcoord.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const))
  have hp : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - w.2.p‖ :=
    continuous_norm.comp (hpcoord.sub continuous_const)
  simpa only [GKEK.kineticOpenCylinder, Set.ofPred_and] using
    ht₁.inter (ht₂.inter ((isOpen_lt hq continuous_const).inter
      (isOpen_lt hp continuous_const)))

set_option maxHeartbeats 400000 in
-- The coordinate estimates combine the sheared position and parabolic time bounds.
private theorem cExpansionAmbientClosedSubset {d : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : 0 < s) (hsmall : s < (1 / 20 : ℝ) / 210)
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder
      (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ k)) (by positivity)
      (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
        (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2,
        GKEK.Phase.mk 0 0)) :
    GKEK.kineticCylinder (40 * s) (by positivity)
      (GKEK.kolmogorovMul z (10 * s ^ 2, GKEK.Phase.mk 0 0)) ⊆
        GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  have ha : (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) ≤ (1 / 20 : ℝ) / 14 := by
    have hpow : (7 : ℝ) ^ k ≥ 7 := by
      have hk' : 1 ≤ k := hk
      calc
        (7 : ℝ) ^ k ≥ (7 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hk'
        _ = 7 := by norm_num
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (7 : ℝ) ^ k)
      (by norm_num : (0 : ℝ) < 14)]
    nlinarith
  have hc : 1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) ≤ 1 / 20 := by
    calc
      1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) ≤
          1 / 20 / 2 + (1 / 20 : ℝ) / 14 := add_le_add_right ha _
      _ ≤ 1 / 20 := by norm_num
  have hz' := hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp] at hz'
  rcases hz' with ⟨hzt, hztop, hzq, hzp⟩
  have hzqClean :
      ‖z.2.ofLp.1‖ <
        (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 3 := by
    simpa using hzq
  have hzpClean :
      ‖z.2.ofLp.2‖ <
        1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by
    simpa using hzp
  have hzq' : ‖z.2.ofLp.1‖ < (1 / 20 : ℝ) ^ 3 := by
    exact lt_of_lt_of_le hzqClean (by gcongr)
  have hzp' : ‖z.2.ofLp.2‖ < 1 / 20 := lt_of_lt_of_le hzpClean hc
  have hztlower : -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 < z.1 := by
    have hradSq :
        (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 ≤
          (1 / 20 : ℝ) ^ 2 := by
      have hc0 : 0 ≤ 1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hc)
        (show 0 ≤ (1 / 20 : ℝ) +
          (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) by positivity), hc0]
    have hcenter :
        -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 ≤
          -5 / 2 * (1 / 20 : ℝ) ^ 2 +
            (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2 -
              (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 := by
      nlinarith [hradSq]
    exact lt_of_le_of_lt hcenter hzt
  have hztupper : z.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 := by
    have hradSq :
        (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 ≤
          (1 / 20 : ℝ) ^ 2 := by
      have hc0 : 0 ≤ 1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hc)
        (show 0 ≤ (1 / 20 : ℝ) +
          (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) by positivity), hc0]
    have hcenter :
        -5 / 2 * (1 / 20 : ℝ) ^ 2 +
            (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2 ≤
          -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 := by nlinarith [hradSq]
    exact hztop.trans hcenter
  have h40s : 40 * s ≤ (1 / 105 : ℝ) := by
    calc
      40 * s ≤ 40 * ((1 / 20 : ℝ) / 210) :=
        mul_le_mul_of_nonneg_left hsmall.le (by norm_num)
      _ = 1 / 105 := by norm_num
  have hs2 : s ^ 2 ≤ ((1 / 20 : ℝ) / 210) ^ 2 := by
    gcongr
  have hs3 : s ^ 3 ≤ ((1 / 20 : ℝ) / 210) ^ 3 := by
    gcongr
  intro y hy
  have hy' := hy
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp] at hy'
  rcases hy' with ⟨hyt, hytop, hyq, hyp⟩
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp, sub_zero, smul_zero]
  have htlo :
      z.1 - 3 * (1 / 20 : ℝ) ^ 2 - 1590 * s ^ 2 < y.1 := by
    calc
      z.1 - 3 * (1 / 20 : ℝ) ^ 2 - 1590 * s ^ 2 ≤ z.1 - 1590 * s ^ 2 := by
        have : 0 ≤ 3 * (1 / 20 : ℝ) ^ 2 := by positivity
        linarith
      _ = z.1 + 10 * s ^ 2 - (40 * s) ^ 2 := by ring
      _ < y.1 := hyt
  have hthi : y.1 ≤ -2 * (1 / 20 : ℝ) ^ 2 + 10 * s ^ 2 := by
    calc
      y.1 ≤ z.1 + 10 * s ^ 2 := hytop
      _ ≤ -2 * (1 / 20 : ℝ) ^ 2 + 10 * s ^ 2 := by linarith [hztupper]
  have htimeLo : -1 < y.1 := by
    have hs2' := hs2
    norm_num at hs2'
    norm_num at hztlower
    nlinarith
  have htimeHi : y.1 ≤ 0 := by
    norm_num at hztupper
    norm_num at hs2
    nlinarith
  have hpbound : ‖y.2.ofLp.2‖ < 1 := by
    have hyz : ‖y.2.ofLp.2‖ ≤ ‖z.2.ofLp.2‖ +
        ‖y.2.ofLp.2 - z.2.ofLp.2‖ := by
      calc
        ‖y.2.ofLp.2‖ = ‖z.2.ofLp.2 + (y.2.ofLp.2 - z.2.ofLp.2)‖ := by congr 1; abel
        _ ≤ ‖z.2.ofLp.2‖ + ‖y.2.ofLp.2 - z.2.ofLp.2‖ := norm_add_le _ _
    have hyps : ‖y.2.ofLp.2 - z.2.ofLp.2‖ < 40 * s := by
      simpa only [add_zero] using hyp
    nlinarith [norm_nonneg y.2.ofLp.2, norm_nonneg z.2.ofLp.2]
  have htshift : |y.1 - (z.1 + 10 * s ^ 2)| ≤ (40 * s) ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hyt, hytop]
  have hqbound : ‖y.2.ofLp.1‖ < 1 := by
    have hyq' : ‖y.2.ofLp.1 - (z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2) -
        (y.1 - (z.1 + 10 * s ^ 2)) • z.2.ofLp.2‖ < (40 * s) ^ 3 := by
      simpa only [WithLp.fst, WithLp.snd, add_zero, smul_zero] using hyq
    have htri : ‖y.2.ofLp.1‖ ≤
        ‖y.2.ofLp.1 - (z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2) -
          (y.1 - (z.1 + 10 * s ^ 2)) • z.2.ofLp.2‖ +
        ‖z.2.ofLp.1‖ + 10 * s ^ 2 * ‖z.2.ofLp.2‖ +
          |y.1 - (z.1 + 10 * s ^ 2)| * ‖z.2.ofLp.2‖ := by
      calc
        ‖y.2.ofLp.1‖ = ‖(y.2.ofLp.1 - (z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2) -
            (y.1 - (z.1 + 10 * s ^ 2)) • z.2.ofLp.2) +
              (z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2) +
                (y.1 - (z.1 + 10 * s ^ 2)) • z.2.ofLp.2‖ := by congr 1; abel
        _ ≤ _ := by
          calc
            _ ≤ ‖y.2.ofLp.1 - (z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2) -
                (y.1 - (z.1 + 10 * s ^ 2)) • z.2.ofLp.2‖ +
                ‖z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2‖ +
                ‖(y.1 - (z.1 + 10 * s ^ 2)) • z.2.ofLp.2‖ := norm_add₃_le
            _ ≤ _ := by
              have hcenter :
                  ‖z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2‖ ≤
                    ‖z.2.ofLp.1‖ + 10 * s ^ 2 * ‖z.2.ofLp.2‖ := by
                calc
                  ‖z.2.ofLp.1 + (10 * s ^ 2) • z.2.ofLp.2‖ ≤
                      ‖z.2.ofLp.1‖ + ‖(10 * s ^ 2) • z.2.ofLp.2‖ := norm_add_le _ _
                  _ = ‖z.2.ofLp.1‖ + 10 * s ^ 2 * ‖z.2.ofLp.2‖ := by
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              rw [norm_smul, Real.norm_eq_abs]
              nlinarith [hcenter]
    have htime : (40 * s) ^ 2 * ‖z.2.ofLp.2‖ ≤ 1600 * s ^ 2 * (1 / 20 : ℝ) := by
      calc
        (40 * s) ^ 2 * ‖z.2.ofLp.2‖ ≤ (40 * s) ^ 2 * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hzp'.le (sq_nonneg _)
        _ = 1600 * s ^ 2 * (1 / 20 : ℝ) := by ring
    have hshift : 10 * s ^ 2 * ‖z.2.ofLp.2‖ ≤ 10 * s ^ 2 * (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hzp'.le (by positivity)
    norm_num at hzq'
    nlinarith [norm_nonneg z.2.ofLp.2, norm_nonneg y.2.ofLp.1, hs2, hs3, h40s,
      htri, htime, hshift, hzq']
  norm_num
  exact ⟨htimeLo, htimeHi, hqbound, hpbound⟩

private theorem cExpansionAmbientOpenSubset {d : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : 0 < s) (hsmall : s < (1 / 20 : ℝ) / 210)
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder
      (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ k)) (by positivity)
      (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
        (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2,
        GKEK.Phase.mk 0 0)) :
    GKEK.kineticOpenCylinder (40 * s) (by positivity)
      (GKEK.kolmogorovMul z (10 * s ^ 2, GKEK.Phase.mk 0 0)) ⊆
        GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  have hpow : (7 : ℝ) ^ k ≥ 7 := by
    calc
      (7 : ℝ) ^ k ≥ (7 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hk
      _ = 7 := by norm_num
  have ha : (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) ≤ (1 / 20 : ℝ) / 14 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (7 : ℝ) ^ k)
      (by norm_num : (0 : ℝ) < 14)]
    nlinarith
  have hc : 1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) ≤ 1 / 20 := by
    calc
      1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) ≤
          1 / 20 / 2 + (1 / 20 : ℝ) / 14 := add_le_add_right ha _
      _ ≤ 1 / 20 := by norm_num
  have hz' := hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp] at hz'
  rcases hz' with ⟨_, hztop, _, _⟩
  have hradSq :
      (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 ≤
        (1 / 20 : ℝ) ^ 2 := by
    have hc0 : 0 ≤ 1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ (1 / 20 : ℝ) +
        (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) by positivity), hc0]
  have hztop : z.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 := by
    nlinarith [hztop, hradSq]
  have hs2 : s ^ 2 ≤ ((1 / 20 : ℝ) / 210) ^ 2 := by gcongr
  have htime : 10 * s ^ 2 < 2 * (1 / 20 : ℝ) ^ 2 := by
    nlinarith [hs2]
  have hwtop : (GKEK.kolmogorovMul z
      (10 * s ^ 2, GKEK.Phase.mk 0 0)).1 < 0 := by
    simp only [GKEK.kolmogorovMul]
    nlinarith [hztop, htime]
  intro y hy
  rcases hy with ⟨hylow, yhtop, hyq, hyp⟩
  have hyclosed : y ∈ GKEK.kineticCylinder (40 * s) (by positivity)
      (GKEK.kolmogorovMul z (10 * s ^ 2, GKEK.Phase.mk 0 0)) :=
    ⟨hylow, yhtop.le, hyq, hyp⟩
  have hunit := cExpansionAmbientClosedSubset k hk s hs hsmall z hz hyclosed
  have hunit' := hunit
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp] at hunit'
  norm_num at hunit'
  rcases hunit' with ⟨hlo, hhi, hq, hp⟩
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp, sub_zero, smul_zero]
  norm_num
  refine ⟨hlo, ?_, ?_, ?_⟩
  · exact lt_trans yhtop (by simpa only [GKEK.kolmogorovMul] using hwtop)
  · simpa using hq
  · simpa using hp

private theorem cExpansionTargetInCover {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder s hs
      (GKEK.kolmogorovMul z (10 * s ^ 2, GKEK.Phase.mk 0 0)) ⊆
    coveringCylinder (3 * s) (by positivity) z := by
  intro y hy
  have hy' := hy
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp] at hy'
  rcases hy' with ⟨hylow, yhtop, hyq, hyp⟩
  simp only [coveringCylinder, GKEK.kineticCylinder, Set.mem_ofPred_eq,
    GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    WithLp.ofLp_toLp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    nlinarith [hylow]
  · nlinarith [yhtop, sq_nonneg s]
  · have hcancel :
        y.2.ofLp.1 - (z.2.ofLp.1 + 0 + (2 * (3 * s) ^ 2) • z.2.ofLp.2) -
          (y.1 - (z.1 + 2 * (3 * s) ^ 2)) • (z.2.ofLp.2 + 0) =
        y.2.ofLp.1 - (z.2.ofLp.1 + 0 + (10 * s ^ 2) • z.2.ofLp.2) -
          (y.1 - (z.1 + 10 * s ^ 2)) • (z.2.ofLp.2 + 0) := by
      module
    rw [hcancel]
    have hrad : s ^ 3 ≤ (2 * (3 * s)) ^ 3 := by
      have hs3nonneg : 0 ≤ s ^ 3 := by positivity
      nlinarith [hs3nonneg]
    exact lt_of_lt_of_le hyq hrad
  · have hrad : s ≤ 2 * (3 * s) := by nlinarith [hs]
    exact lt_of_lt_of_le hyp hrad

private theorem cExpansionAlphaOverFifteen {k : ℕ} (hk : 1 ≤ k) :
    (((1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) / 15) ≤ (1 / 20 : ℝ) / 210 := by
  have hpow : (7 : ℝ) ≤ (7 : ℝ) ^ k := by
    calc
      (7 : ℝ) = (7 : ℝ) ^ 1 := by norm_num
      _ ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hden : (210 : ℝ) ≤ 30 * (7 : ℝ) ^ k := by nlinarith
  have hrecip : (30 * (7 : ℝ) ^ k)⁻¹ ≤ (210 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity : (0 : ℝ) < 30 * (7 : ℝ) ^ k)
      (by norm_num : (0 : ℝ) < 210)).2 hden
  calc
    (((1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) / 15) =
        (1 / 20 : ℝ) * (30 * (7 : ℝ) ^ k)⁻¹ := by field_simp; ring
    _ ≤ (1 / 20 : ℝ) * (210 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hrecip (by norm_num)
    _ = (1 / 20 : ℝ) / 210 := by ring

private theorem cExpansionLocalExpansion {d : ℕ} (hd : 0 < d)
    (lam Λ δ M s : ℝ) (hδpos : 0 < δ) (hδlt : δ < 1)
    (hMμ : 1 / Classical.choose
      ((Classical.choose_spec (GKEK.Internal.Regularity.measureToPointwiseTheorem
        (d := d) hd lam Λ)).2 δ hδpos hδlt) < M)
    (hs : 0 < s) (h2s : 0 < 2 * s) (h2s20 : 2 * s ≤ 1 / 20)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0))
    (hH : GKEK.IsKineticCylinderH (40 * s) (by positivity) w f)
    (hweak : GKEK.IsWeakSupersolution
      (GKEK.kineticOpenCylinder (40 * s) (by positivity) w) A B (fun _ => 0) f)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (40 * s) (by positivity) w), 0 ≤ f z)
    (hdensity : ENNReal.ofReal δ *
      volume (GKEK.kineticCylinder (2 * s) (by positivity)
        (GKEK.kolmogorovMul w (-2 * (2 * s) ^ 2, GKEK.Phase.mk 0 0))) ≤
      volume ({z | M ≤ f z} ∩ GKEK.kineticCylinder (2 * s) (by positivity)
        (GKEK.kolmogorovMul w (-2 * (2 * s) ^ 2, GKEK.Phase.mk 0 0)))) :
    ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder s hs w), 1 < f z := by
  rcases expansionOfPositivity (d := d) hd lam Λ δ hδpos hδlt with
    ⟨hμpos, hμlt, hexpand⟩
  have hHρ : GKEK.IsKineticCylinderH (20 * (2 * s)) (by positivity) w f := by
    simpa only [show 20 * (2 * s) = 40 * s by ring] using hH
  have hweakρ : GKEK.IsWeakSupersolution
      (GKEK.kineticOpenCylinder (20 * (2 * s)) (by positivity) w)
      A B (fun _ => 0) f := by
    simpa only [show 20 * (2 * s) = 40 * s by ring] using hweak
  have hnonnegρ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (20 * (2 * s)) (by positivity) w), 0 ≤ f z := by
    simpa only [show 20 * (2 * s) = 40 * s by ring] using hnonneg
  have hresult :=
    hexpand M (2 * s) hMμ h2s h2s20 A B f w hcoef hHρ hweakρ hnonnegρ hdensity
  simpa only [show (2 * s) / 2 = s by ring] using hresult

set_option maxHeartbeats 400000 in
-- The full target and its local positivity expansion exceed the default elaboration budget.
set_option linter.style.longLine false in
/-- The expansion in cover step in the proof of the weak and strong kinetic Harnack inequalities.
For each selected critical cylinder, expand positivity on its translated target and retain the
covering, nesting, disjointness, and volume conclusions used in the weak Harnack iteration. -/
theorem weakHarnackExpansionInCover {d : ℕ} (hd : 0 < d) (lam Λ δ₀ δ M : ℝ) (hδ₀ : δ₀ = 1 / ((60 * 210 : ℝ) ^ (4 * d + 2))) (hδ : δ = δ₀ / (210 : ℝ) ^ (4 * d + 2)) (hδpos : 0 < δ) (hδlt : δ < 1) (hM : 2 ≤ M) (hMμ : 1 / Classical.choose ((Classical.choose_spec (GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ)).2 δ hδpos hδlt) < M) : ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (h : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) → GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h → GKEK.IsWeakSupersolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)), 0 ≤ h z) → sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ h z} < 1 → ∀ k : ℕ, 1 ≤ k → let n : ℕ := 4 * d + 2; let r₀ : ℝ := 1 / 20; let α : ℕ → ℝ := fun j => r₀ / (2 * (7 : ℝ) ^ (j - 1)); let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun j => GKEK.kineticCylinder (r₀ / 2 + α j) (by positivity) (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α j) ^ 2 / 2, GKEK.Phase.mk 0 0); let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun j => {z | z ∈ Q j ∧ M ^ j ≤ h z}; (volume (Aₖ k) ≤ ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * volume (Q k)) → ∃ s : (ℝ × GKEK.Phase d → ℝ), ∃ J : Set (ℝ × GKEK.Phase d), ∃ hsJ : ∀ z (_hzJ : z ∈ J), 0 < s z, J.Countable ∧ (∀ z (hzJ : z ∈ J), z ∈ Aₖ (k + 1) ∧ s z < α (k + 1) / 15 ∧ ENNReal.ofReal δ₀ * volume (GKEK.Internal.Regularity.coveringCylinder (d := d) (s z) (hsJ z hzJ) z) < volume (Aₖ (k + 1) ∩ GKEK.Internal.Regularity.coveringCylinder (d := d) (s z) (hsJ z hzJ) z) ∧ volume (Aₖ (k + 1) ∩ GKEK.Internal.Regularity.coveringCylinder (d := d) (15 * s z) (by exact mul_pos (by norm_num) (hsJ z hzJ)) z) ≤ ENNReal.ofReal δ₀ * volume (GKEK.Internal.Regularity.coveringCylinder (d := d) (15 * s z) (by exact mul_pos (by norm_num) (hsJ z hzJ)) z)) ∧ (∀ z (hzJ : z ∈ J), ∀ w (hwJ : w ∈ J), z ≠ w → Disjoint (GKEK.Internal.Regularity.coveringCylinder (d := d) (3 * s z) (by exact mul_pos (by norm_num) (hsJ z hzJ)) z) (GKEK.Internal.Regularity.coveringCylinder (d := d) (3 * s w) (by exact mul_pos (by norm_num) (hsJ w hwJ)) w)) ∧ (∀ᵐ x ∂volume.restrict (Aₖ (k + 1)), ∃ z, ∃ hzJ : z ∈ J, x ∈ GKEK.Internal.Regularity.coveringCylinder (d := d) (15 * s z) (by exact mul_pos (by norm_num) (hsJ z hzJ)) z) ∧ (∀ z (hzJ : z ∈ J), let w : ℝ × GKEK.Phase d := GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0); let Qtarget : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder (s z) (hsJ z hzJ) w; GKEK.kineticCylinder (40 * s z) (by exact mul_pos (by norm_num) (hsJ z hzJ)) w ⊆ GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ∧ Qtarget ⊆ GKEK.Internal.Regularity.coveringCylinder (d := d) (3 * s z) (by exact mul_pos (by norm_num) (hsJ z hzJ)) z ∧ Qtarget ⊆ Q k ∧ volume Qtarget * (2 : ℝ≥0∞) ^ n = volume (GKEK.Internal.Regularity.coveringCylinder (d := d) (s z) (hsJ z hzJ) z) ∧ (∀ᵐ y ∂volume.restrict Qtarget, y ∈ Aₖ k)) ∧ (∀ z (hzJ : z ∈ J), ∀ w (hwJ : w ∈ J), z ≠ w → Disjoint (GKEK.kineticCylinder (s z) (hsJ z hzJ) (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))) (GKEK.kineticCylinder (s w) (hsJ w hwJ) (GKEK.kolmogorovMul w (10 * (s w) ^ 2, GKEK.Phase.mk 0 0)))) := by
  classical
  intro A B h hcoef hH hweak hnonneg hessinf k hk
  dsimp only
  intro hInd
  have hInd' : volume ({z | z ∈ GKEK.kineticCylinder (d := d)
      (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity)
      (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
        (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2,
        GKEK.Phase.mk 0 0) ∧ M ^ k ≤ h z}) ≤
      ENNReal.ofReal ((1 / ((60 * 210 : ℝ) ^ (4 * d + 2))) *
        Real.rpow 210 (-(((4 * d + 2) * k : ℕ) : ℝ))) *
        volume (GKEK.kineticCylinder (d := d)
          (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity)
          (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
            (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2,
            GKEK.Phase.mk 0 0)) := by
    simpa only [hδ₀] using hInd
  have hsel := weakHarnackCriticalSelection M hM h k hk hInd'
  dsimp only at hsel
  rcases hsel with ⟨s, J, hsJ, hcount, hdata, hdisjoint, hcover⟩
  refine ⟨s, J, hsJ, hcount, ?_, hdisjoint, hcover, ?_, ?_⟩
  · intro z hzJ
    simpa only [hδ₀] using hdata z hzJ
  · intro z hzJ
    have hselected := hdata z hzJ
    have hselected' := hselected
    simp only [Nat.add_sub_cancel] at hselected'
    rcases hselected' with ⟨hzA, hsbound, hdensity₀, hlarge⟩
    have hsSmall : s z < (1 / 20 : ℝ) / 210 :=
      lt_of_lt_of_le hsbound (cExpansionAlphaOverFifteen hk)
    have hzQ : z ∈ GKEK.kineticCylinder (d := d)
        (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) (by positivity)
        (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
          (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2,
          GKEK.Phase.mk 0 0) := hzA.1
    have hclosed := cExpansionAmbientClosedSubset k hk (s z) (hsJ z hzJ)
      hsSmall z hzQ
    have hopenSubset := cExpansionAmbientOpenSubset k hk (s z) (hsJ z hzJ)
      hsSmall z hzQ
    have htargetCover := cExpansionTargetInCover (s z) (hsJ z hzJ) z
    have hmargin := weakHarnackInductionMargin M hM h k hk hInd'
    dsimp only at hmargin
    have h3small : 3 * s z ≤ (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by
      have hs15 : 15 * s z < (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by
        calc
          15 * s z < 15 * ((1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) / 15) :=
            mul_lt_mul_of_pos_left hsbound (by norm_num)
          _ = (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := by ring
      calc
        3 * s z ≤ 15 * s z := by nlinarith [hsJ z hzJ]
        _ ≤ (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k) := hs15.le
    have hcoverQ := (hmargin z hzQ (3 * s z)
      (mul_pos (by norm_num) (hsJ z hzJ)) h3small).1
    have htargetQ : GKEK.kineticCylinder (s z) (hsJ z hzJ)
        (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0)) ⊆
        GKEK.kineticCylinder (d := d)
          (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity)
          (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
            (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2,
            GKEK.Phase.mk 0 0) := by
      intro y hy
      exact hcoverQ (htargetCover hy)
    refine ⟨hclosed, htargetCover, htargetQ, ?_, ?_⟩
    · have hvolTarget :=
        (GKEK.Internal.Regularity.cylinders (d := d) (s z) (hsJ z hzJ)
          (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))).2.2.2
      have hcenter :=
        (GKEK.Internal.Regularity.cylinders (d := d) (2 * s z)
          (mul_pos (by norm_num) (hsJ z hzJ))
          (GKEK.kolmogorovMul z (2 * (s z) ^ 2, GKEK.Phase.mk 0 0))).2.2.2
      have hvolCover : volume (coveringCylinder (s z) (hsJ z hzJ) z) =
          ENNReal.ofReal ((2 * s z) ^ (4 * d + 2)) *
            volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) := by
        simpa only [coveringCylinder] using hcenter
      have hscale : ENNReal.ofReal ((2 * s z) ^ (4 * d + 2)) =
          ENNReal.ofReal ((s z) ^ (4 * d + 2)) * (2 : ENNReal) ^ (4 * d + 2) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * d + 2)),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        ac_rfl
      rw [hvolTarget, hvolCover]
      calc
        ENNReal.ofReal ((s z) ^ (4 * d + 2)) *
            volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) * (2 : ENNReal) ^ (4 * d + 2) =
            (ENNReal.ofReal ((s z) ^ (4 * d + 2)) *
              (2 : ENNReal) ^ (4 * d + 2)) *
              volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
                (0, GKEK.Phase.mk 0 0)) := by ac_rfl
        _ = ENNReal.ofReal ((2 * s z) ^ (4 * d + 2)) *
            volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) := by rw [← hscale]
    · let c : ℝ := (M ^ k)⁻¹
      have hMpos : 0 < M := by linarith
      have hMkpos : 0 < M ^ k := pow_pos hMpos k
      have hcpos : 0 < c := by dsimp [c]; positivity
      have hcancel : M ^ k * c = 1 := by
        dsimp [c]
        exact mul_inv_cancel₀ (ne_of_gt hMkpos)
      have hfactor : c * M ^ (k + 1) = M := by
        rw [pow_succ]
        calc
          c * (M ^ k * M) = (M ^ k * c) * M := by ring
          _ = M := by rw [hcancel]; ring
      have h40s : 0 < 40 * s z := mul_pos (by norm_num) (hsJ z hzJ)
      have hunitOpen := cExpansionOpenCylinderIsOpen (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)
      have hlocalOpen := cExpansionOpenCylinderIsOpen (d := d) (40 * s z)
        h40s (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))
      rcases hH with ⟨G, hf, hG, hgrad⟩
      have hgradLocal := cExpansionWeakGradientRestrict hlocalOpen hopenSubset hgrad
      have hHLocal : GKEK.IsKineticCylinderH (40 * s z) h40s
          (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0)) h := by
        refine ⟨G, hf.mono_measure (Measure.restrict_mono_set volume hclosed),
          hG.mono_measure (Measure.restrict_mono_set volume hclosed), hgradLocal⟩
      have hweakLocal := cExpansionWeakSupersolutionRestrict hunitOpen hlocalOpen
        hopenSubset A B h hweak
      have hscaledH := cExpansionScaleCylinderH (40 * s z) h40s
        (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0)) h hHLocal c
      have hscaledWeak := cExpansionScaleWeakSupersolution
        (GKEK.kineticOpenCylinder (40 * s z) h40s
          (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0)))
        A B h hweakLocal c hcpos.le
      have hnonnegLocal₀ := MeasureTheory.ae_mono
        (Measure.restrict_mono_set volume hclosed) hnonneg
      have hnonnegLocal : ∀ᵐ y ∂volume.restrict
          (GKEK.kineticCylinder (40 * s z) h40s
            (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))),
          0 ≤ c * h y := by
        filter_upwards [hnonnegLocal₀] with y hy
        exact mul_nonneg hcpos.le hy
      have hρ : 0 < 2 * s z := mul_pos (by norm_num) (hsJ z hzJ)
      have hρ20 : 2 * s z ≤ 1 / 20 := by
        nlinarith [hsSmall]
      have hdensity : ENNReal.ofReal δ *
          volume (coveringCylinder (s z) (hsJ z hzJ) z) ≤
          volume ({y | M ≤ c * h y} ∩ coveringCylinder (s z) (hsJ z hzJ) z) := by
        have hset : ({y | y ∈ GKEK.kineticCylinder (d := d)
            (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) (by positivity)
            (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
              (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2,
              GKEK.Phase.mk 0 0) ∧ M ^ (k + 1) ≤ h y} ∩
            coveringCylinder (s z) (hsJ z hzJ) z) ⊆
            ({y | M ≤ c * h y} ∩ coveringCylinder (s z) (hsJ z hzJ) z) := by
          intro y hy
          refine ⟨?_, hy.2⟩
          have hmul := mul_le_mul_of_nonneg_left hy.1.2 hcpos.le
          calc
            M = c * M ^ (k + 1) := hfactor.symm
            _ ≤ c * h y := hmul
        have hδ₀pos : 0 < δ₀ := by rw [hδ₀]; positivity
        have h210 : (1 : ℝ) ≤ (210 : ℝ) ^ (4 * d + 2) :=
          one_le_pow₀ (by norm_num)
        have hδle : δ ≤ δ₀ := by
          rw [hδ]
          exact div_le_self hδ₀pos.le h210
        have hdens0 : ENNReal.ofReal δ₀ *
            volume (coveringCylinder (s z) (hsJ z hzJ) z) <
            volume ({y | y ∈ GKEK.kineticCylinder (d := d)
              (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) (by positivity)
              (-5 / 2 * (1 / 20 : ℝ) ^ 2 +
                (1 / 20 / 2 + (1 / 20 : ℝ) / (2 * (7 : ℝ) ^ k)) ^ 2 / 2,
                GKEK.Phase.mk 0 0) ∧ M ^ (k + 1) ≤ h y} ∩
              coveringCylinder (s z) (hsJ z hzJ) z) := by
          simpa only [hδ₀] using hdensity₀
        have hcoeff : ENNReal.ofReal δ *
            volume (coveringCylinder (s z) (hsJ z hzJ) z) ≤
            ENNReal.ofReal δ₀ * volume (coveringCylinder (s z) (hsJ z hzJ) z) := by
          gcongr
        exact le_trans hcoeff (le_trans hdens0.le (measure_mono hset))
      have hcenter : GKEK.kolmogorovMul
          (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))
          (-2 * (2 * s z) ^ 2, GKEK.Phase.mk 0 0) =
          GKEK.kolmogorovMul z (2 * (s z) ^ 2, GKEK.Phase.mk 0 0) := by
        apply Prod.ext
        · simp only [GKEK.kolmogorovMul]
          ring
        · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
          apply Prod.ext
          · ext i
            simp [GKEK.kolmogorovMul, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p]
            ring
          · simp [GKEK.kolmogorovMul, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p]
      have hAE := cExpansionLocalExpansion hd lam Λ δ M (s z) hδpos hδlt hMμ
        (hsJ z hzJ) hρ hρ20 A B (fun y => c * h y)
        (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))
        hcoef hscaledH hscaledWeak hnonnegLocal (by
          simpa only [coveringCylinder, hcenter] using hdensity)
      have htargetMeas : MeasurableSet
          (GKEK.kineticCylinder (s z) (hsJ z hzJ)
            (GKEK.kolmogorovMul z (10 * (s z) ^ 2, GKEK.Phase.mk 0 0))) := by
        simp only [GKEK.kineticCylinder, Set.ofPred_and]
        exact (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
              (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))
      filter_upwards [hAE, ae_restrict_mem htargetMeas] with y hy hytarget
      refine ⟨htargetQ hytarget, ?_⟩
      · have hmul := mul_lt_mul_of_pos_left hy hMkpos
        have hstrict : M ^ k < h y := by
          calc
            M ^ k = M ^ k * 1 := by ring
            _ < M ^ k * (c * h y) := hmul
            _ = h y := by rw [← mul_assoc, hcancel, one_mul]
        exact le_of_lt hstrict
  · intro z hzJ w hwJ hne
    have hdisj := hdisjoint z hzJ w hwJ hne
    have htargetCover₁ := cExpansionTargetInCover (s z) (hsJ z hzJ) z
    have htargetCover₂ := cExpansionTargetInCover (s w) (hsJ w hwJ) w
    rw [Set.disjoint_left] at hdisj ⊢
    intro y hyz hyw
    exact hdisj (htargetCover₁ hyz) (htargetCover₂ hyw)

end GKEK.Internal.Regularity

end
