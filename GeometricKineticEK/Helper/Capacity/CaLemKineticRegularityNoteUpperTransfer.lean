/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalUpper

/-! # Proof-note finite-penalty upper transfer

The note upper transfer step in the proof of Lemma (ca:lem:kinetic-regularity). -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

section Helpers

variable {d : ℕ}

private theorem utOpenCylinder_isOpen (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqv : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p :=
    hq.sub continuous_const |>.sub ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpv : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p :=
    hp.sub continuous_const
  exact htime₁.inter (htime₂.inter
    ((isOpen_lt (continuous_norm.comp hqv) continuous_const).inter
      (isOpen_lt (continuous_norm.comp hpv) continuous_const)))

private theorem utOpenCylinder_subset (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem utCylinder_measure_pos (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    0 < volume (GKEK.kineticCylinder r hr z₀) := by
  refine lt_of_lt_of_le ?_ (measure_mono (utOpenCylinder_subset r hr z₀))
  refine (utOpenCylinder_isOpen r hr z₀).measure_pos volume ⟨(z₀.1 - r ^ 2 / 2,
    GKEK.Phase.mk (z₀.2.q + (-(r ^ 2 / 2)) • z₀.2.p) z₀.2.p), ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : (z₀.2.q + (-(r ^ 2 / 2)) • z₀.2.p) - z₀.2.q - ((z₀.1 - r ^ 2 / 2) - z₀.1) • z₀.2.p
        = 0 := by
      have h : (z₀.1 - r ^ 2 / 2) - z₀.1 = -(r ^ 2 / 2) := by ring
      rw [h]; abel
    simpa [GKEK.Phase.mk, GKEK.Phase.q, this] using hr3
  · simpa [GKEK.Phase.mk, GKEK.Phase.p] using hr


private theorem utCylinder_measurableSet (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

/-- For `g ∈ L²(μ)`, the real number `‖g‖_{L²(μ)}` is the square root of `∫ g²`. -/
private theorem utToReal_eLpNorm_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

/-- An essentially bounded vector field on a set has an almost-everywhere norm bound there. -/
private theorem utExists_ae_norm_le {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup β] {B : α → β} (hB : MemLp B ⊤ μ) :
    ∃ Λ : ℝ, ∀ᵐ x ∂μ, ‖B x‖ ≤ Λ := by
  have hfin : eLpNormEssSup B μ < ⊤ := by
    have := hB.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hB.aestronglyMeasurable] at this
  refine ⟨(eLpNormEssSup B μ).toReal, ?_⟩
  filter_upwards [eNorm_ae_le_eLpNormEssSup B μ] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hx

/-- The positive part `(u - M)₊` of a nonnegative `u` is dominated by `u` once `0 ≤ M`. -/
private theorem utTruncation_norm_le {u M : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M) :
    ‖max (u - M) 0‖ ≤ ‖u‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hu]
  exact max_le (by linarith) hu

/-- Level truncations compose additively. -/
private theorem utTruncation_comp (u M : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    max (max (u - M) 0 - C) 0 = max (u - (M + C)) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A level `M` with `f ≤ M` almost everywhere, for a strong `L²` limit `f` of nonnegative
functions on a cylinder, is nonnegative: otherwise `f_j - f ≥ -M > 0` stays bounded away from
zero in `L²`. -/
private theorem utLevel_nonneg (R : ℝ) (hR : 0 < R) (z₀ : ℝ × GKEK.Phase d)
    (fFamily : {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ) (f : ℝ × GKEK.Phase d → ℝ)
    (hfL2 : MemLp f (2 : ℝ≥0∞) (volume.restrict (GKEK.kineticCylinder R hR z₀)))
    (hfFamilyL2 : ∀ j, MemLp (fFamily j) (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder R hR z₀)))
    (hnonneg : ∀ j, ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R hR z₀), 0 ≤ fFamily j z)
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R hR z₀), f z ≤ M)
    (hstrong : Tendsto (fun j : {r : ℝ // 0 < r} =>
      GKEK.Internal.Cauchy.localLpNorm (fFamily j - f) 2 (GKEK.kineticCylinder R hR z₀))
      atTop (𝓝 0)) :
    0 ≤ M := by
  by_contra hneg
  replace hneg : M < 0 := not_le.mp hneg
  set μ : Measure (ℝ × GKEK.Phase d) := volume.restrict (GKEK.kineticCylinder R hR z₀) with hμ
  have hm : 0 < -M := by linarith
  have hμuniv : 0 < μ Set.univ := by
    rw [hμ, Measure.restrict_apply_univ]
    exact utCylinder_measure_pos R hR z₀
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμuniv
  set K : ℝ≥0∞ := ‖(-M)‖ₑ * μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) with hK
  have hle : ∀ j, K ≤ eLpNorm (fFamily j - f) 2 μ := by
    intro j
    have h1 : eLpNorm (fun _ : ℝ × GKEK.Phase d => -M) 2 μ ≤ eLpNorm (fFamily j - f) 2 μ := by
      refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
      filter_upwards [hnonneg j, hM] with z hz1 hz2
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_of_pos hm, abs_of_nonneg (by linarith)]
      linarith
    rwa [eLpNorm_const _ (by norm_num) hμ0] at h1
  have hfin : ∀ j, eLpNorm (fFamily j - f) 2 μ ≠ ⊤ := fun j =>
    ((hfFamilyL2 j).sub hfL2).eLpNorm_lt_top.ne
  have hKne : K ≠ ⊤ := ne_top_of_le_ne_top (hfin ⟨1, one_pos⟩) (hle ⟨1, one_pos⟩)
  have hKpos : 0 < K := by
    refine ENNReal.mul_pos (eNorm_ne_zero.2 (neg_ne_zero.2 hneg.ne)) ?_
    exact (ENNReal.rpow_pos_of_nonneg hμuniv (by positivity)).ne'
  have hKreal : ∀ j : {r : ℝ // 0 < r}, K.toReal ≤
      GKEK.Internal.Cauchy.localLpNorm (fFamily j - f) 2 (GKEK.kineticCylinder R hR z₀) :=
    fun j => ENNReal.toReal_mono (hfin j) (hle j)
  have hle0 := ge_of_tendsto' hstrong hKreal
  exact absurd hle0 (not_le.2 (ENNReal.toReal_pos hKpos.ne' hKne))

/-- The level truncation `(u - M)₊` of a nonnegative `L²` upper-bound subsolution is again an
upper-bound subsolution and lies in the cylinder space `H`; this uses the truncation admissibility
field of the subsolution class (the renormalization lemma). -/
private theorem utTruncation (R : ℝ) (hR : 0 < R) (z₀ : ℝ × GKEK.Phase d) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (u : ℝ × GKEK.Phase d → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hL2 : MemLp u (2 : ℝ≥0∞) (volume.restrict (GKEK.kineticCylinder R hR z₀)))
    (hu : GKEK.IsKineticCylinderUpperBoundSubsolution R hR z₀ γ ε B u) :
    GKEK.IsKineticCylinderH R hR z₀ (fun z => max (u z - M) 0) ∧
      GKEK.IsKineticCylinderUpperBoundSubsolution R hR z₀ γ ε B
        (fun z => max (u z - M) 0) := by
  obtain ⟨hnn, G, hweak, hbdd, hGmem, hBbdd, htrunc⟩ := hu
  obtain ⟨GM, hweakM, hGMmem⟩ := htrunc M hM0
  have hmeas : AEStronglyMeasurable (fun z => max (u z - M) 0)
      (volume.restrict (GKEK.kineticCylinder R hR z₀)) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hL2.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hdom : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R hR z₀),
      ‖max (u z - M) 0‖ ≤ ‖u z‖ := by
    filter_upwards [hnn] with z hz using utTruncation_norm_le hz hM0
  have hgL2 : MemLp (fun z => max (u z - M) 0) (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder R hR z₀)) := hL2.mono hmeas hdom
  refine ⟨⟨GM, hgL2, hGMmem, hweakM.1⟩, ?_, GM, hweakM, hbdd.mono hmeas hdom, hGMmem, hBbdd, ?_⟩
  · exact Filter.Eventually.of_forall fun z => le_max_right _ _
  · intro C hC
    obtain ⟨GC, hweakC, hGCmem⟩ := htrunc (M + C) (add_nonneg hM0 hC)
    refine ⟨GC, ?_, hGCmem⟩
    have hfun : (fun z => max (max (u z - M) 0 - C) 0) = fun z => max (u z - (M + C)) 0 := by
      funext z
      exact utTruncation_comp (u z) M hC
    rw [hfun]
    exact hweakC

end Helpers


/-- **The note upper transfer step in the proof of Lemma (ca:lem:kinetic-regularity)**. For fixed
`ℓ`, stationary finite-penalty upper-bound subsolutions `f_k` on `Q^{z₀}_{2ℓ}` with strong local
`L²` limit `f ≤ M` satisfy `ess sup_{Q^{z₀}_{ℓ/2}} f_k ≤ M + e_k` with
`e_k = C_ℓ ‖(f_k - M)₊‖_{L²(Q^{z₀}_{2ℓ})} → 0`; the constant `C_ℓ` is independent of `k`. The
truncation `(f_k - M)₊` is admissible by the truncation field of
`IsKineticCylinderUpperBoundSubsolution` (the renormalization lemma), and the upper estimate is
Theorem A (the local upper bound for kinetic subsolutions) at the strict pair `Q_{ℓ/2} ⊂ Q_{2ℓ}`, in
the form of the rescaled interface `GKEK.Internal.Regularity.localUpperInterface`. -/
theorem kineticRegularityNoteUpperTransfer {d : ℕ} (hd : 0 < d) (γ ε : ℝ) (hγ : 0 < γ)
    (hε : 0 < ε) (ell : ℝ) (hell : 0 < ell) (z₀ : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (uFamily : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (fFamily : {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ)
    (hreflect : ∀ j w, fFamily j w = (uFamily j).1 (GKEK.Phase.mk (-w.2.q) w.2.p))
    (f : ℝ × GKEK.Phase d → ℝ)
    (hfL2 : MemLp f (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder (2 * ell) (by positivity) z₀)))
    (hfFamilyL2 : ∀ j, MemLp (fFamily j) (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder (2 * ell) (by positivity) z₀)))
    (M : ℝ)
    (hM : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (2 * ell) (by positivity) z₀), f z ≤ M)
    (hsub : ∀ j, GKEK.IsKineticCylinderUpperBoundSubsolution (2 * ell) (by positivity) z₀ γ ε B
      (fFamily j))
    (hstrong : Tendsto (fun j : {r : ℝ // 0 < r} =>
      GKEK.Internal.Cauchy.localLpNorm (fFamily j - f) 2
        (GKEK.kineticCylinder (2 * ell) (by positivity) z₀)) atTop (𝓝 0)) :
    ∃ Ctransfer : ℝ, 0 ≤ Ctransfer ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (ell / 2) (by positivity) z₀),
        fFamily j z ≤ M + Ctransfer * Real.sqrt
          (∫ z in GKEK.kineticCylinder (2 * ell) (by positivity) z₀,
            (max (fFamily j z - M) 0) ^ 2 ∂volume)) ∧
      Tendsto (fun j : {r : ℝ // 0 < r} => Ctransfer * Real.sqrt
        (∫ z in GKEK.kineticCylinder (2 * ell) (by positivity) z₀,
          (max (fFamily j z - M) 0) ^ 2 ∂volume)) atTop (𝓝 0) := by
  classical
  -- the reflection identity `hreflect` plays no role in the estimate
  have _ := hreflect
  have hell2 : 0 < 2 * ell := by positivity
  have hnn : ∀ j, ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (2 * ell) hell2 z₀),
      0 ≤ fFamily j z := fun j => (hsub j).1
  have hM0 : 0 ≤ M := utLevel_nonneg (2 * ell) hell2 z₀ fFamily f hfL2 hfFamilyL2 hnn M hM hstrong
  have htr := fun j => utTruncation (2 * ell) hell2 z₀ γ ε B (fFamily j) M hM0
    (hfFamilyL2 j) (hsub j)
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ, ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (2 * ell) hell2 z₀), ‖B z‖ ≤ Λ₀ := by
    obtain ⟨_, _, _, _, _, hBbdd, _⟩ := hsub ⟨1, one_pos⟩
    exact utExists_ae_norm_le hBbdd
  have hBbound : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (2 * ell) hell2 z₀),
      ‖B z‖ ≤ max (γ * ε) Λ₀ := by
    filter_upwards [hΛ₀] with z hz using hz.trans (le_max_right _ _)
  obtain ⟨C, hCpos, hC⟩ := GKEK.Internal.Regularity.localUpperInterface hd (γ * ε)
    (max (γ * ε) Λ₀) (ell / 2) (2 * ell) (by positivity) (by linarith)
  have hbound : ∀ j, ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (ell / 2) (by positivity) z₀),
      max (fFamily j z - M) 0 ≤ C * (eLpNorm (fun z => max (fFamily j z - M) 0) 2
        (volume.restrict (GKEK.kineticCylinder (2 * ell) hell2 z₀))).toReal := by
    intro j
    obtain ⟨_, _, _, _, _, _, hb⟩ := hC z₀ γ ε B (fun z => max (fFamily j z - M) 0)
      (mul_pos hγ hε) ⟨le_rfl, le_max_left _ _⟩ (htr j).1 (htr j).2 hBbound
      (Filter.Eventually.of_forall fun z => le_max_right _ _)
    exact hb
  have hgL2 : ∀ j, MemLp (fun z => max (fFamily j z - M) 0) (2 : ℝ≥0∞)
      (volume.restrict (GKEK.kineticCylinder (2 * ell) hell2 z₀)) :=
    fun j => (htr j).1.choose_spec.1
  have hsq : ∀ j, (eLpNorm (fun z => max (fFamily j z - M) 0) 2
        (volume.restrict (GKEK.kineticCylinder (2 * ell) hell2 z₀))).toReal =
      Real.sqrt (∫ z in GKEK.kineticCylinder (2 * ell) hell2 z₀,
        (max (fFamily j z - M) 0) ^ 2 ∂volume) := fun j => utToReal_eLpNorm_two (hgL2 j)
  have hdom : ∀ j, Real.sqrt (∫ z in GKEK.kineticCylinder (2 * ell) hell2 z₀,
        (max (fFamily j z - M) 0) ^ 2 ∂volume) ≤
      GKEK.Internal.Cauchy.localLpNorm (fFamily j - f) 2
        (GKEK.kineticCylinder (2 * ell) hell2 z₀) := by
    intro j
    have hdiff : MemLp (fFamily j - f) (2 : ℝ≥0∞)
        (volume.restrict (GKEK.kineticCylinder (2 * ell) hell2 z₀)) :=
      (hfFamilyL2 j).sub hfL2
    have hloc : GKEK.Internal.Cauchy.localLpNorm (fFamily j - f) 2
        (GKEK.kineticCylinder (2 * ell) hell2 z₀) =
        Real.sqrt (∫ z in GKEK.kineticCylinder (2 * ell) hell2 z₀,
          (fFamily j z - f z) ^ 2 ∂volume) := by
      unfold GKEK.Internal.Cauchy.localLpNorm
      rw [utToReal_eLpNorm_two hdiff]
      rfl
    rw [hloc]
    refine Real.sqrt_le_sqrt (integral_mono_ae (hgL2 j).integrable_sq hdiff.integrable_sq ?_)
    filter_upwards [hM] with z hz
    rcases le_total (fFamily j z - M) 0 with h | h
    · rw [max_eq_right h]; simpa using sq_nonneg (fFamily j z - f z)
    · rw [max_eq_left h]; nlinarith
  refine ⟨C, hCpos.le, fun j => ?_, ?_⟩
  · filter_upwards [hbound j] with z hz
    rw [hsq j] at hz
    have h1 : fFamily j z - M ≤ max (fFamily j z - M) 0 := le_max_left _ _
    linarith
  · have hlim : Tendsto (fun j : {r : ℝ // 0 < r} => C *
        GKEK.Internal.Cauchy.localLpNorm (fFamily j - f) 2
          (GKEK.kineticCylinder (2 * ell) hell2 z₀)) atTop (𝓝 0) := by
      simpa using hstrong.const_mul C
    exact squeeze_zero (fun j => mul_nonneg hCpos.le (Real.sqrt_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (hdom j) hCpos.le) hlim

end GKEK.Internal.Capacity

end
