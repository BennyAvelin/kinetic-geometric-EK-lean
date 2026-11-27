/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmA
public import GeometricKineticEK.Helper.Regularity.KrThmCWeak

/-! # Strong Harnack estimate -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff
set_option linter.style.haveILetI false

namespace GKEK.Internal.Regularity

private theorem cStrongOpenCylinderSubsetClosed {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem cStrongKineticOpenCylinderIsOpen {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop
  have hshear : Continuous (fun z : ℝ × GKEK.Phase d => (z.1 - z₀.1) • z₀.2.p) :=
    (continuous_fst.sub continuous_const).smul continuous_const
  have hqexpr : Continuous
      (fun z : ℝ × GKEK.Phase d =>
        z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub continuous_const).sub hshear
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem cStrongCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hrr : r ≤ R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem cStrongPastCylinderSubsetUnit {d : ℕ} :
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq, zero_sub, sub_zero, smul_zero] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at ht ⊢
    nlinarith
  · norm_num at htop ⊢
    linarith
  · have hq' : ‖z.2.ofLp.1‖ < (1 : ℝ) := by
      calc
        ‖z.2.ofLp.1‖ < (1 / 40 : ℝ) ^ 3 := by exact hq
        _ < 1 := by norm_num
    simpa using hq'
  · have hp' : ‖z.2.ofLp.2‖ < (1 : ℝ) := by
      calc
        ‖z.2.ofLp.2‖ < (1 / 40 : ℝ) := by exact hp
        _ < 1 := by norm_num
    simpa using hp'

private theorem cStrongPastOpenCylinderSubsetUnit {d : ℕ} :
    GKEK.kineticOpenCylinder (d := d) (1 / 40) (by norm_num)
        (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq, zero_sub, sub_zero, smul_zero] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at ht ⊢
    nlinarith
  · norm_num at htop ⊢
    linarith
  · have hq' : ‖z.2.ofLp.1‖ < (1 : ℝ) := by
      calc
        ‖z.2.ofLp.1‖ < (1 / 40 : ℝ) ^ 3 := by exact hq
        _ < 1 := by norm_num
    simpa using hq'
  · have hp' : ‖z.2.ofLp.2‖ < (1 : ℝ) := by
      calc
        ‖z.2.ofLp.2‖ < (1 / 40 : ℝ) := by exact hp
        _ < 1 := by norm_num
    simpa using hp'

private theorem cStrongOpenCylinderZeroSubsetUnit {d : ℕ} :
    GKEK.kineticOpenCylinder (d := d) (1 / 40) (by norm_num)
        (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq, zero_sub, sub_zero, smul_zero] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · norm_num at ht ⊢
    nlinarith
  · have hq' : ‖z.2.ofLp.1‖ < (1 : ℝ) := by
      calc
        ‖z.2.ofLp.1‖ < (1 / 40 : ℝ) ^ 3 := by exact hq
        _ < 1 := by norm_num
    simpa using hq'
  · have hp' : ‖z.2.ofLp.2‖ < (1 : ℝ) := by
      calc
        ‖z.2.ofLp.2‖ < (1 / 40 : ℝ) := by exact hp
        _ < 1 := by norm_num
    simpa using hp'

private theorem cStrongUnitCylinderBounded {d : ℕ} :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  simp only [sub_zero, smul_zero] at hq hp
  have hq' : ‖z.2.q‖ ≤ (1 : ℝ) := by
    simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ (1 : ℝ) := by
    simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 3
  rw [dist_zero_right]
  change ‖z‖ ≤ 3
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 3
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
      change z.2 = WithLp.toLp 2 (WithLp.fst z.2, WithLp.snd z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 3 := by
        have hqcoord : ‖z.2.q‖ ≤ 1 := by simpa [GKEK.Phase.q] using hq.le
        have hpcoord : ‖z.2.p‖ ≤ 1 := by simpa [GKEK.Phase.p] using hp.le
        linarith

private theorem cStrongCylinderVolumePos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0)) := by
  let U := GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)
  have hUopen : IsOpen U := cStrongKineticOpenCylinderIsOpen r hr _
  have hpoint : (-r ^ 2 / 2, GKEK.Phase.mk (0 : GKEK.Pos d) 0) ∈ U := by
    dsimp [U, GKEK.kineticOpenCylinder]
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      zero_sub, sub_zero, smul_zero, norm_zero]
    constructor
    · nlinarith [sq_pos_of_pos hr]
    constructor
    · nlinarith [sq_pos_of_pos hr]
    constructor
    · exact pow_pos hr 3
    · exact hr
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨_, hpoint⟩
  have hUsub : U ⊆ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) :=
    cStrongOpenCylinderSubsetClosed hr (0, GKEK.Phase.mk 0 0)
  exact lt_of_lt_of_le hUpos (measure_mono hUsub)

private theorem cStrongSetIntegralEqOfZeroOff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D V : Set α} (hD : MeasurableSet D) (hVD : V ⊆ D)
    (g : α → ℝ) (hg : ∀ x ∈ D \ V, g x = 0) :
    ∫ x in D, g x ∂μ = ∫ x in V, g x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hVD hg

private theorem cStrongMomentumPartialZeroOutside {d : ℕ}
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

private theorem cStrongPositionPartialZeroOutside {d : ℕ}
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

private theorem cStrongTestZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))

private theorem cStrongGradPZeroOutside {d : ℕ}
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
  exact cStrongMomentumPartialZeroOutside φ z i hz

private theorem cStrongGradQZeroOutside {d : ℕ}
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
        _ = inner ℝ
            (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q)
            (EuclideanSpace.single i 1) := by
              rw [EuclideanSpace.inner_single_right]
              simp
        _ = _ := inner_gradient_left]
  exact cStrongPositionPartialZeroOutside φ z i hz

private theorem cStrongDTZeroOutside {d : ℕ}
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

private theorem cStrongTransportZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.kineticTransport φ z = 0 := by
  rw [GKEK.kineticTransport, cStrongDTZeroOutside φ z hz,
    cStrongGradQZeroOutside φ z hz]
  simp

private theorem cStrongWeakGradientRestrict {d : ℕ}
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
    have hleft := cStrongSetIntegralEqOfZeroOff (μ := volume) hD.measurableSet hVD
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) (by
        intro z hz
        rw [cStrongMomentumPartialZeroOutside φ z i
          (fun hz' => hz.2 (hφV hz')), mul_zero])
    have hright := cStrongSetIntegralEqOfZeroOff (μ := volume) hD.measurableSet hVD
      (fun z => G z i * φ z) (by
        intro z hz
        rw [cStrongTestZeroOutside φ z
          (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      ∫ z in V, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in D, G z i * φ z ∂volume := hidentity
      _ = -∫ z in V, G z i * φ z ∂volume := by rw [hright]

private theorem cStrongWeakSubsolutionRestrict {d : ℕ}
    {D V : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D) (hV : IsOpen V)
    (hVD : V ⊆ D)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsub : GKEK.IsWeakSubsolution D A B S f) :
    GKEK.IsWeakSubsolution V A B S f := by
  rcases hsub with ⟨G, hG⟩
  rcases hG with ⟨hgrad, hineq⟩
  refine ⟨G, ⟨cStrongWeakGradientRestrict hD hV hVD f G hgrad, ?_⟩⟩
  intro φ hφ hφV hφnonneg
  have hφD : tsupport φ ⊆ D := hφV.trans hVD
  have hineqD := hineq φ hφ hφD hφnonneg
  have htransport := cStrongSetIntegralEqOfZeroOff (μ := volume) hD.measurableSet hVD
    (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      rw [cStrongTransportZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), mul_zero])
  have hflux := cStrongSetIntegralEqOfZeroOff (μ := volume) hD.measurableSet hVD
    (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      rw [cStrongGradPZeroOutside φ z
        (fun hz' => hz.2 (hφV hz'))]
      simp)
  have hsource := cStrongSetIntegralEqOfZeroOff (μ := volume) hD.measurableSet hVD
    (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
      intro z hz
      rw [cStrongTestZeroOutside φ z
        (fun hz' => hz.2 (hφV hz'))]
      simp)
  rw [htransport, hflux, hsource] at hineqD
  exact hineqD

private theorem cStrongKineticCylinderHRestrict {d : ℕ}
    {r R : ℝ} {hr : 0 < r} {hR : 0 < R}
    {z₀ z₁ : ℝ × GKEK.Phase d}
    (hQ : GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₁)
    (hU : GKEK.kineticOpenCylinder r hr z₀ ⊆
      GKEK.kineticOpenCylinder R hR z₁)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH R hR z₁ f) :
    GKEK.IsKineticCylinderH r hr z₀ f := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  refine ⟨G, hf.mono_measure (Measure.restrict_mono_set volume hQ),
    hG.mono_measure (Measure.restrict_mono_set volume hQ),
    cStrongWeakGradientRestrict
      (cStrongKineticOpenCylinderIsOpen R hR z₁)
      (cStrongKineticOpenCylinderIsOpen r hr z₀) hU f G hweak⟩

private theorem cStrongENNRealBoundToReal {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {f s : α → ℝ} {p : ℝ≥0∞} {C : ℝ}
    (hC : 0 < C) (hf : MemLp f p ν) (hs : MemLp s ⊤ ν)
    (hbound : ∀ᵐ x ∂μ,
      ENNReal.ofReal (max (f x) 0) ≤
        ENNReal.ofReal C * eLpNorm f p ν + ENNReal.ofReal C * eLpNorm s ⊤ ν) :
    ∀ᵐ x ∂μ, f x ≤ C * ((eLpNorm f p ν).toReal + (eLpNorm s ⊤ ν).toReal) := by
  have hF : ENNReal.ofReal (eLpNorm f p ν).toReal = eLpNorm f p ν :=
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top
  have hS : ENNReal.ofReal (eLpNorm s ⊤ ν).toReal = eLpNorm s ⊤ ν :=
    ENNReal.ofReal_toReal hs.eLpNorm_ne_top
  have hsum : ENNReal.ofReal C * eLpNorm f p ν + ENNReal.ofReal C * eLpNorm s ⊤ ν =
      ENNReal.ofReal (C * ((eLpNorm f p ν).toReal + (eLpNorm s ⊤ ν).toReal)) := by
    calc
      _ = ENNReal.ofReal C * (eLpNorm f p ν + eLpNorm s ⊤ ν) := by rw [← mul_add]
      _ = ENNReal.ofReal C *
          (ENNReal.ofReal (eLpNorm f p ν).toReal + ENNReal.ofReal (eLpNorm s ⊤ ν).toReal) := by
            rw [hF, hS]
      _ = ENNReal.ofReal C * ENNReal.ofReal
          ((eLpNorm f p ν).toReal + (eLpNorm s ⊤ ν).toReal) := by
            rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      _ = _ := (ENNReal.ofReal_mul hC.le).symm
  have hRnonneg : 0 ≤ C * ((eLpNorm f p ν).toReal + (eLpNorm s ⊤ ν).toReal) := by
    positivity
  filter_upwards [hbound] with x hx
  have hreal : ENNReal.ofReal (max (f x) 0) ≤
      ENNReal.ofReal (C * ((eLpNorm f p ν).toReal + (eLpNorm s ⊤ ν).toReal)) := by
    rw [← hsum]
    exact hx
  have hmax : max (f x) 0 ≤
      C * ((eLpNorm f p ν).toReal + (eLpNorm s ⊤ ν).toReal) :=
    (ENNReal.ofReal_le_ofReal_iff hRnonneg).1 hreal
  exact le_trans (le_max_left _ _) hmax

private theorem cStrongENormEqMoment {d : ℕ} {ζ : ℝ}
    (hζ : 0 < ζ) (f : ℝ × GKEK.Phase d → ℝ)
    (Q : Set (ℝ × GKEK.Phase d))
    (hMem : MemLp f (ENNReal.ofReal ζ) (volume.restrict Q))
    (hnonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ f z) :
    (eLpNorm f (ENNReal.ofReal ζ) (volume.restrict Q)).toReal =
      Real.rpow (∫ z in Q, Real.rpow (f z) ζ ∂volume) (1 / ζ) := by
  have hp0 : ENNReal.ofReal ζ ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hptop : ENNReal.ofReal ζ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm := hMem.eLpNorm_eq_integral_rpow_norm hp0 hptop
  have htoreal : (ENNReal.ofReal ζ).toReal = ζ := ENNReal.toReal_ofReal hζ.le
  have hinv : (ENNReal.ofReal ζ).toReal⁻¹ = 1 / ζ := by
    rw [htoreal]
    simp [one_div]
  have hinv' : ζ⁻¹ = 1 / ζ := by
    simp [one_div]
  have hintegral :
      (∫ z in Q, ‖f z‖ ^ (ENNReal.ofReal ζ).toReal ∂volume) =
        ∫ z in Q, Real.rpow (f z) ζ ∂volume := by
    apply integral_congr_ae
    filter_upwards [hnonneg] with z hz
    simp [Real.norm_eq_abs, abs_of_nonneg hz, htoreal]
  have hrawIntegralNonneg :
      0 ≤ ∫ z in Q, ‖f z‖ ^ (ENNReal.ofReal ζ).toReal ∂volume :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (f z)) _
  calc
    _ = (∫ z in Q, ‖f z‖ ^ (ENNReal.ofReal ζ).toReal ∂volume) ^
        (ENNReal.ofReal ζ).toReal⁻¹ := by
          rw [hnorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hrawIntegralNonneg _)]
    _ = Real.rpow (∫ z in Q, Real.rpow (f z) ζ ∂volume) (1 / ζ) := by
          rw [hintegral, htoreal]
          exact congrArg (fun a : ℝ => Real.rpow
            (∫ z in Q, Real.rpow (f z) ζ ∂volume) a) hinv'

private theorem cStrongSourceMemLp {d : ℕ}
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S : ℝ × GKEK.Phase d → ℝ) (lam Λ : ℝ)
    (hcoef : CoefficientClass lam Λ A B S) : MemLp S ⊤ volume := by
  rcases hcoef with ⟨_, _, _, _, _, _, hS⟩
  simpa [GKEK.EssentiallyBoundedOn] using hS

/-- The strong step in the proof of the weak and strong kinetic Harnack inequalities. The local
upper bound and the weak Harnack moment estimate combine to give the earlier essential supremum
bound with one structural constant. -/
theorem weakHarnackStrongEstimate {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
      CoefficientClass lam Λ A B S →
      GKEK.IsWeakSolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B S f →
      GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) f →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
      let r₀ : ℝ := 1 / 20
      let Qlater : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
          (0, GKEK.Phase.mk 0 0)
      let Qpast : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r₀ / 4) (by positivity)
          (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0)
      ∀ᵐ z ∂volume.restrict Qpast,
        f z ≤ C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ f z} +
          (eLpNorm S ⊤ (volume.restrict
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal) := by
  classical
  obtain ⟨ζ, Cw, hζ, hζle, hCw, hWeak⟩ :=
    weakHarnackWeakEstimate (d := d) hd lam Λ
  have hAdata := localUpperBound (d := d) hd lam Λ
    (1 / 80) (1 / 40) ζ (by norm_num) (by norm_num) (by norm_num) hζ
  obtain ⟨Ca, hCa, hA⟩ := hAdata
  refine ⟨Ca * (Cw + 1), mul_pos hCa (by linarith), ?_⟩
  intro A B S f hcoef hf hH hnonneg
  dsimp only
  let Qone : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Uone : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Rmid : ℝ := 1 / 40
  let rsmall : ℝ := 1 / 80
  let zpast : ℝ × GKEK.Phase d :=
    (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
  let zzero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let QpastBig : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder Rmid (by norm_num) zpast
  let QpastSmall : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder rsmall (by norm_num) zpast
  let UpastBig : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder Rmid (by norm_num) zpast
  let QlaterBig : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder Rmid (by norm_num) zzero
  let QlaterSmall : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder rsmall (by norm_num) zzero
  let UlaterBig : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder Rmid (by norm_num) zzero
  have hQpastBig : QpastBig ⊆ Qone := by
    simpa [QpastBig, Qone, Rmid, zpast] using
      (cStrongPastCylinderSubsetUnit (d := d))
  have hUpastBig : UpastBig ⊆ Uone := by
    simpa [UpastBig, Uone, Rmid, zpast] using
      (cStrongPastOpenCylinderSubsetUnit (d := d))
  have hQlaterBig : QlaterBig ⊆ Qone := by
    simpa [QlaterBig, Qone, Rmid, zzero] using
      cStrongCylinderMono (d := d) (r := (1 / 40 : ℝ)) (R := 1)
        (by norm_num) (by norm_num) (by norm_num) zzero
  have hUlaterBig : UlaterBig ⊆ Uone := by
    simpa [UlaterBig, Uone, Rmid, zzero] using
      (cStrongOpenCylinderZeroSubsetUnit (d := d))
  have hQpastSmall : QpastSmall ⊆ QpastBig := by
    simpa [QpastSmall, QpastBig, rsmall, Rmid, zpast] using
      (cStrongCylinderMono (d := d) (by norm_num) (by norm_num)
        (by norm_num : (1 / 80 : ℝ) ≤ 1 / 40) zpast)
  have hQlaterSmall : QlaterSmall ⊆ QlaterBig := by
    simpa [QlaterSmall, QlaterBig, rsmall, Rmid, zzero] using
      (cStrongCylinderMono (d := d) (by norm_num) (by norm_num)
        (by norm_num : (1 / 80 : ℝ) ≤ 1 / 40) zzero)
  have hHpast : GKEK.IsKineticCylinderH Rmid (by norm_num) zpast f := by
    exact cStrongKineticCylinderHRestrict hQpastBig hUpastBig f hH
  have hHlater : GKEK.IsKineticCylinderH Rmid (by norm_num) zzero f := by
    exact cStrongKineticCylinderHRestrict hQlaterBig hUlaterBig f hH
  have hSubpast : GKEK.IsWeakSubsolution UpastBig A B S f :=
    cStrongWeakSubsolutionRestrict
      (cStrongKineticOpenCylinderIsOpen 1 (by norm_num) zzero)
      (cStrongKineticOpenCylinderIsOpen Rmid (by norm_num) zpast)
      hUpastBig A B S f hf.1
  have hSglobal := cStrongSourceMemLp A B S lam Λ hcoef
  have hSone : MemLp S ⊤ (volume.restrict Qone) :=
    hSglobal.mono_measure Measure.restrict_le_self
  have hSpast : MemLp S ⊤ (volume.restrict QpastBig) :=
    hSone.mono_measure (Measure.restrict_mono_set volume hQpastBig)
  have hSlater : MemLp S ⊤ (volume.restrict QlaterBig) :=
    hSone.mono_measure (Measure.restrict_mono_set volume hQlaterBig)
  have hfnonnegPast : ∀ᵐ z ∂volume.restrict QpastBig, 0 ≤ f z :=
    ae_mono (Measure.restrict_mono_set volume hQpastBig) hnonneg
  have hfnonnegLater : ∀ᵐ z ∂volume.restrict QlaterBig, 0 ≤ f z :=
    ae_mono (Measure.restrict_mono_set volume hQlaterBig) hnonneg
  have hQoneFinite : volume Qone < ⊤ := by
    simpa [Qone, Measure.restrict_apply_univ] using
      cStrongUnitCylinderBounded (d := d) |>.measure_lt_top
  letI instStrongUnitFinite : IsFiniteMeasure (volume.restrict Qone) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hQoneFinite⟩
  have hHunit := hH
  rcases hH with ⟨G, hf2, hG2, hGweak⟩
  have hp2 : ENNReal.ofReal ζ ≤ (2 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal ζ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hζle
      _ ≤ 2 := by norm_num
  have hfζone : MemLp f (ENNReal.ofReal ζ) (volume.restrict Qone) :=
    hf2.mono_exponent hp2
  have hfζpast : MemLp f (ENNReal.ofReal ζ) (volume.restrict QpastBig) :=
    hfζone.mono_measure (Measure.restrict_mono_set volume hQpastBig)
  have hfζlater : MemLp f (ENNReal.ofReal ζ) (volume.restrict QlaterBig) :=
    hfζone.mono_measure (Measure.restrict_mono_set volume hQlaterBig)
  have hWeakEstimate := hWeak A B S f hcoef hf.2 hHunit hnonneg
  have hWeakMoment :
      Real.rpow (∫ z in QpastBig, Real.rpow (f z) ζ ∂volume) (1 / ζ) ≤
        Cw * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
          (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by
    simpa [QpastBig, QlaterBig, Qone, Rmid, zpast, zzero,
      show (20 : ℝ)⁻¹ / 2 = (40 : ℝ)⁻¹ by norm_num,
      show (1 / 20 : ℝ) ^ 2 = (20 ^ 2 : ℝ)⁻¹ by norm_num] using hWeakEstimate
  have hPastNormEq := cStrongENormEqMoment hζ f QpastBig hfζpast hfnonnegPast
  have hPastMomentBound :
      (eLpNorm f (ENNReal.ofReal ζ) (volume.restrict QpastBig)).toReal ≤
        Cw * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
          (eLpNorm S ⊤ (volume.restrict Qone)).toReal) :=
    calc
      _ = Real.rpow (∫ z in QpastBig, Real.rpow (f z) ζ ∂volume) (1 / ζ) :=
        hPastNormEq
      _ ≤ _ := hWeakMoment
  have hAupperPast := hA zpast A B S f hcoef hHpast hSubpast hfnonnegPast
  have hPastRealBound := cStrongENNRealBoundToReal hCa hfζpast hSpast hAupperPast
  have hSubLater : GKEK.IsWeakSubsolution UlaterBig A B S f :=
    cStrongWeakSubsolutionRestrict
      (cStrongKineticOpenCylinderIsOpen 1 (by norm_num) zzero)
      (cStrongKineticOpenCylinderIsOpen Rmid (by norm_num) zzero)
      hUlaterBig A B S f hf.1
  have hAupperLater := hA zzero A B S f hcoef hHlater hSubLater hfnonnegLater
  have hLaterRealBound := cStrongENNRealBoundToReal hCa hfζlater hSlater hAupperLater
  let Mlater : ℝ := Ca * ((eLpNorm f (ENNReal.ofReal ζ)
      (volume.restrict QlaterBig)).toReal +
      (eLpNorm S ⊤ (volume.restrict QlaterBig)).toReal)
  have hLaterSmallUpper : ∀ᵐ z ∂volume.restrict QlaterSmall, f z ≤ Mlater := by
    simpa [Mlater, QlaterSmall, QlaterBig, rsmall, Rmid, zzero] using hLaterRealBound
  have hQlaterSmallPos : 0 < volume QlaterSmall := by
    simpa [QlaterSmall, rsmall, zzero] using
      (cStrongCylinderVolumePos (d := d) (r := rsmall) (by norm_num))
  have hBddSmall : BddAbove
      {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} := by
    refine ⟨Mlater, ?_⟩
    intro a ha
    have hboth : ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z ∧ f z ≤ Mlater :=
      ha.and hLaterSmallUpper
    obtain ⟨z, _, haz, hzm⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae
        (μ := volume) (s := QlaterSmall) (ne_of_gt hQlaterSmallPos) hboth
    linarith
  let Mlower : ℝ := Classical.choose hBddSmall
  have hMlower : ∀ a ∈ {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z},
      a ≤ Mlower := Classical.choose_spec hBddSmall
  have hInfSubset :
      {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} ⊆
        {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} := by
    intro a ha
    exact ae_mono (Measure.restrict_mono_set volume hQlaterSmall) ha
  have hInfNonempty :
      ({a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z}).Nonempty :=
    ⟨0, hfnonnegLater⟩
  have hInfBoundBig : BddAbove
      {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} :=
    ⟨Mlower, fun a ha => hMlower a (hInfSubset ha)⟩
  have hInfCompare :
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} ≤
        sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} :=
    csSup_le_csSup hBddSmall hInfNonempty hInfSubset
  have hInfNonnegBig : 0 ≤
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} :=
    le_csSup hInfBoundBig (show 0 ∈
      {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} from hfnonnegLater)
  have hSNormMono :
      (eLpNorm S ⊤ (volume.restrict QpastBig)).toReal ≤
        (eLpNorm S ⊤ (volume.restrict Qone)).toReal := by
    apply ENNReal.toReal_mono hSone.eLpNorm_ne_top
    exact eLpNorm_mono_measure S (Measure.restrict_mono_set volume hQpastBig)
  have hsourceCombined :
      (eLpNorm f (ENNReal.ofReal ζ) (volume.restrict QpastBig)).toReal +
          (eLpNorm S ⊤ (volume.restrict QpastBig)).toReal ≤
        (Cw + 1) *
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by
    have hbase :
        sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal ≤
          sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal := by linarith [hInfCompare]
    calc
      _ ≤ Cw * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) +
          (eLpNorm S ⊤ (volume.restrict Qone)).toReal :=
        add_le_add hPastMomentBound hSNormMono
      _ ≤ Cw * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) +
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by
        exact add_le_add_right
          (le_add_of_nonneg_left hInfNonnegBig)
          (Cw * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal))
      _ = (Cw + 1) *
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterBig, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by ring
      _ ≤ (Cw + 1) *
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by
          apply mul_le_mul_of_nonneg_left hbase
          linarith
  have hfinal : ∀ᵐ z ∂volume.restrict QpastSmall,
      f z ≤ Ca * (Cw + 1) *
        (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} +
          (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by
    filter_upwards [hPastRealBound] with z hz
    calc
      f z ≤ Ca * ((eLpNorm f (ENNReal.ofReal ζ)
          (volume.restrict QpastBig)).toReal +
          (eLpNorm S ⊤ (volume.restrict QpastBig)).toReal) := hz
      _ ≤ Ca * ((Cw + 1) *
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal)) :=
        mul_le_mul_of_nonneg_left hsourceCombined hCa.le
      _ = Ca * (Cw + 1) *
          (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict QlaterSmall, a ≤ f z} +
            (eLpNorm S ⊤ (volume.restrict Qone)).toReal) := by ring
  simpa [QpastSmall, QlaterSmall, Qone, rsmall, zpast, zzero,
    show (20 : ℝ)⁻¹ / 4 = (80 : ℝ)⁻¹ by norm_num,
    show (1 / 20 : ℝ) ^ 2 = (1 / 400 : ℝ) by norm_num] using hfinal

end GKEK.Internal.Regularity

end
